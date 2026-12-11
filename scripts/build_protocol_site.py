"""Build the static Protocol Rosetta catalog from the checkout and curated records."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from html import escape
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import urlsplit

from lean_affected import affected
from protocol_sequence import sequence_graph


ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
REPO = "https://github.com/ANRGUSC/espnow-protocols-rust"
ORDER = (
    "hello", "flooding", "echo", "aodv", "leader-election", "consensus", "two-phase-commit",
    "coap-confirmable", "trickle", "tag-aggregation", "g-counter", "spray-and-wait",
    "paged-dissemination", "ctp-collection", "distributed-snapshot", "stabilizing-ring", "push-sum",
    "ftsp-sync", "sixp-schedule", "orw-forwarding", "beacon-etx", "bcp-collection",
)
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
DECL = re.compile(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)\b")
TOKENS = re.compile(r"/-|-/|--[^\n]*|\(|\)|\{|\}|\[|\]|:=|\bwhere\b")


@dataclass(frozen=True)
class Declaration:
    path: str
    line: int
    statement: str
    context: tuple[str, ...]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8-sig")


def href(url, label, attributes=""):
    return f'<a href="{escape(url)}" {attributes}>{escape(label)}</a>'


def code(value):
    return f"<code>{escape(value)}</code>"


def checked_path(path):
    target = ROOT / path
    if not target.resolve().is_relative_to(ROOT) or not target.exists():
        raise ValueError(f"Missing source path {path}")
    return target


def source_url(revision, path, line=None):
    kind = "tree" if checked_path(path).is_dir() else "blob"
    return f"{REPO}/{kind}/{revision}/{path}" + (f"#L{line}" if line else "")


def source(revision, record):
    path = record["path"]
    symbol = record.get("symbol")
    line = None
    if symbol:
        declaration = "fn" if path.endswith(".rs") else "(?:def|theorem|lemma|structure|inductive|abbrev)"
        pattern = re.compile(rf"\b{declaration}\s+{re.escape(symbol)}\b")
        names = [i for i, text in enumerate(read(path).splitlines(), 1) if pattern.search(text)]
        if len(names) != 1:
            raise ValueError(f"{path}: expected one definition of {symbol}, found {names}")
        line = names[0]
    return href(source_url(revision, path, line), record.get("label", symbol or Path(path).name))


def lean_signature(text):
    """Find the proof separator while ignoring binder defaults and comments."""
    stack = []
    comment = 0
    opens = {"(": ")", "{": "}", "[": "]"}
    for match in TOKENS.finditer(text):
        token = match[0]
        if token == "/-":
            comment += 1
        elif token == "-/":
            comment -= 1
        elif comment:
            continue
        elif token in opens:
            stack.append(opens[token])
        elif token in opens.values() and stack and stack[-1] == token:
            stack.pop()
        elif token in (":=", "where") and not stack:
            return text[:match.start()].strip()
    raise ValueError(f"Cannot find end of Lean signature: {text[:120]}")


def audit(module):
    directory = ROOT / "proofs" / module
    check_path = f"proofs/{module}/Check.lean"
    names = list(dict.fromkeys(re.findall(rf"`({module}\.[\w.]+)", read(check_path))))
    if not names:
        raise ValueError(f"No audited theorems in {check_path}")
    declarations = defaultdict(list)
    for file in sorted(directory.glob("*.lean")):
        path = file.relative_to(ROOT).as_posix()
        text = read(path)
        scopes = [(None, [])]
        for match in re.finditer(r"^.*$", text, re.M):
            line = match[0].strip()
            namespace = re.match(r"namespace\s+([\w.]+)$", line)
            section = re.match(r"section(?:\s+([\w.]+))?$", line)
            end = re.match(r"end(?:\s+([\w.]+))?$", line)
            declaration = DECL.match(line)
            if namespace:
                scopes.append((namespace[1], []))
            elif section:
                scopes.append((None, []))
            elif end and len(scopes) > 1:
                scopes.pop()
            elif line.startswith(("variable ", "universe ")):
                scopes[-1][1].append(line)
            elif declaration:
                full_name = ".".join([scope for scope, _ in scopes if scope] + [declaration[1]])
                if full_name in names:
                    signature = lean_signature(text[match.start():])
                    number = text.count("\n", 0, match.start()) + 1
                    context = tuple(binder for _, binders in scopes for binder in binders)
                    declarations[full_name].append(Declaration(path, number, signature, context))
    for name in names:
        if len(declarations[name]) != 1:
            raise ValueError(f"{check_path}: unresolved or ambiguous declaration {name}")
    return {name: declarations[name][0] for name in names}


def load_protocols():
    protocols = [
        json.loads(path.read_text(encoding="utf-8-sig"))
        for path in sorted((SITE / "protocols").glob("*.json"))
    ]
    indexed = {protocol["slug"]: protocol for protocol in protocols}
    crates = {path.parent.name for path in (ROOT / "protocols").glob("*/Cargo.toml")}
    if len(indexed) != len(protocols) or indexed.keys() != crates:
        raise ValueError(f"Protocol manifests must map crates exactly once. Missing: {sorted(crates - indexed.keys())}. Unknown: {sorted(indexed.keys() - crates)}.")
    background = json.loads(read("site/protocol-background.json"))
    if background.keys() != indexed.keys():
        raise ValueError(f"Protocol background must cover every manifest. Missing: {sorted(indexed.keys() - background.keys())}. Unknown: {sorted(background.keys() - indexed.keys())}.")
    ordered = sorted(indexed, key=lambda slug: (ORDER.index(slug) if slug in ORDER else len(ORDER), slug))
    for slug in ordered:
        protocol = indexed[slug]
        record = background[slug]
        if not record["context"].strip() or not record["sources"]:
            raise ValueError(f"{slug}: expected background context and at least one reference")
        urls = set()
        for item in record["sources"]:
            url = urlsplit(item["url"])
            if (
                url.scheme != "https" or not url.hostname or url.username or url.password
                or not item["label"].strip() or item["url"] in urls
            ):
                raise ValueError(f"{slug}: invalid or duplicate background reference {item!r}")
            urls.add(item["url"])
        protocol["background"] = record
        protocol.setdefault("example", f"protocols/{slug}")
        protocol.setdefault("language", "Rust")
        protocol.setdefault("extractor", "Aeneas")
        if protocol["example"] != f"protocols/{slug}":
            raise ValueError(f"{slug}: example must identify the workspace crate")
        claim_ids = [claim["id"] for claim in protocol["claims"]]
        scenario_ids = [scenario["id"] for scenario in protocol["scenarios"]]
        node_ids = {node["id"] for node in protocol["nodes"]}
        for ids in ([slug], claim_ids, scenario_ids):
            if not ids or len(ids) != len(set(ids)) or not all(SLUG.fullmatch(key) for key in ids):
                raise ValueError(f"{slug}: expected unique stable IDs, got {ids}")
        if protocol["default"] not in claim_ids:
            raise ValueError(f"{slug}: missing default claim {protocol['default']}")
        for scenario in protocol["scenarios"]:
            if not scenario["steps"]:
                raise ValueError(f"{slug}: empty trace for {scenario['id']}")
            for step in scenario["steps"]:
                if set(step["states"]) != node_ids or not set(step.get("active", [])) <= node_ids:
                    raise ValueError(f"{slug}: invalid trace participants in {step['event']}")
        yield protocol


def graph(protocol, step, compact=False):
    nodes = {node["id"]: (node["x"], node["y"]) for node in protocol["nodes"]}
    active = step.get("active", [])
    lost = step.get("kind") in ("drop", "loss", "lost")
    line_elements = []
    event_elements = []
    for first, second in protocol["edges"]:
        x1, y1 = nodes[first]
        x2, y2 = nodes[second]
        parent = [first, second] in step.get("parents", []) or [second, first] in step.get("parents", [])
        line_elements.append(f'<path class="diagram-link{" is-settled" if parent else ""}" d="M{x1} {y1} L{x2} {y2}"/>')
    if len(active) == 2 and active[0] != active[1]:
        points = [nodes[key] for key in active]
        (x1, y1), (x2, y2) = points
        distance = ((x1 - x2) ** 2 + (y1 - y2) ** 2) ** .5
        dx, dy = (x2 - x1) / distance, (y2 - y1) / distance
        end_x, end_y = x2 - dx * 31, y2 - dy * 31
        event_elements.append(f'<path class="diagram-event{" is-lost" if lost else " is-current"}" d="M{x1} {y1} L{end_x:.2f} {end_y:.2f}"/>')
        if lost:
            mx, my = (x1 + x2) / 2, (y1 + y2) / 2
            event_elements.append(f'<path class="diagram-event is-current" d="M{mx-7} {my-7} l14 14 m0 -14 l-14 14"/>')
        else:
            bx, by = end_x - dx * 10, end_y - dy * 10
            event_elements.append(f'<path class="diagram-event is-current" d="M{bx + dy*6:.2f} {by - dx*6:.2f} L{end_x:.2f} {end_y:.2f} L{bx - dy*6:.2f} {by + dx*6:.2f}"/>')
    for first, second in step.get("cleared", []):
        x1, y1 = nodes[first]
        x2, y2 = nodes[second]
        mx, my = (x1 + x2) / 2, (y1 + y2) / 2
        line_elements.append(f'<path class="diagram-link is-settled" d="M{mx-6} {my-6} l12 12 m0 -12 l-12 12"/>')
    node_elements = []
    for key, (x, y) in nodes.items():
        state = escape(step["states"][key])
        status = " is-current" if key in active else ""
        if state.lower().startswith(("accepted", "joined", "complete", "committed", "decided", "v7", "reported")) and not status:
            status = " is-settled"
        label = f'<text class="diagram-state" x="0" y="49">{state}</text>' if not compact else ""
        node_elements.append(f'<g transform="translate({x} {y})"><circle class="diagram-node{status}" r="24"/><text class="diagram-label" y="6">{escape(key)}</text>{label}</g>')
    view = "0 0 640 290"
    classes = "diagram card-diagram" if compact else "diagram"
    return f'<svg class="{classes}" viewBox="{view}" aria-hidden="true">{"".join(line_elements + event_elements + node_elements)}</svg>'


def document(title, prefix, body, *, masthead_end=""):
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{escape(title)}</title>
  <link rel="stylesheet" href="{prefix}assets/style.css">
  <script defer src="{prefix}assets/rosetta.js"></script>
</head>
<body>
<a class="skip-link" href="#main">Skip to content</a>
<header class="masthead"><div class="wrap"><a class="brand" href="{prefix}index.html"><span class="brand-mark" aria-hidden="true"></span>Protocol Rosetta</a>{masthead_end}</div></header>
<main class="wrap" id="main">{body}</main>
<footer class="site-footer"><div class="wrap">{href(REPO, "ANRGUSC / espnow-protocols-rust")}</div></footer>
</body>
</html>
"""


def home(protocols, revision):
    title = "ESPNOW Network Protocols in Rust with Lean Proofs"
    logo = '<img class="anrg-logo" src="./assets/anrg-logo.png" width="42" height="42" alt="ANRG">'
    cards = []
    for protocol in protocols:
        slug = protocol["slug"]
        route = f"protocols/{slug}/"
        steps = protocol["scenarios"][0]["steps"]
        rust = source_url(revision, protocol["example"])
        lean = source_url(revision, f"proofs/{protocol['proof']}")
        cards.append(f"""<article class="protocol-card">
{graph(protocol, steps[min(1, len(steps)-1)], compact=True)}
<div class="card-copy"><h3>{escape(protocol["title"])}</h3><p>{escape(protocol["question"])}</p>
<div class="card-actions">{href(route, "Explore protocol")} {href(rust, "Rust example folder")} {href(lean, "Lean proof folder")}</div></div>
</article>""")
    return document(title, "./", f"""<section class="hero"><h1>{escape(title)}</h1>
<p>Explore how a wireless protocol implemented in Rust on an ESP-32 device behaves, then inspect what its proofs guarantee. Step through a message exchange, choose a claim, and follow it from plain English to the Rust implementation and exact Lean theorem. See which assumptions the result needs, what the simulator tests, and where the guarantee ends.</p>
<p>The repository includes {len(protocols)} Rust protocol demos, a multi-device host simulator, and ESP32-C3 firmware. Aeneas translates selected Rust logic into Lean, and CI rechecks affected proofs when the code changes.</p>
<p><a class="repository-link" href="{REPO}"><img src="./assets/github-mark.svg" width="16" height="16" alt=""><span>Main repository: ANRGUSC/espnow-protocols-rust</span></a></p></section>
<section aria-labelledby="catalog"><h2 id="catalog">Explore the protocols</h2><div class="protocol-grid">{"".join(cards)}</div></section>
<p class="source-list after-catalog">{href(source_url(revision, "examples/firmware"), "Shared firmware example")} · {href(source_url(revision, "sim"), "Host simulator")} · {href(source_url(revision, "tech-report/espnow-verification.pdf"), "Technical report (PDF)")}</p>""", masthead_end=logo)


def trace(protocol, revision):
    options = []
    scenarios = []
    transcripts = []
    for scenario in protocol["scenarios"]:
        key, title = escape(scenario["id"]), escape(scenario["title"])
        options.append(f'<option value="{key}">{title}</option>')
        frames, items = [], []
        previous = None
        for index, step in enumerate(scenario["steps"]):
            event, caption = escape(step["event"]), escape(step["caption"])
            states = []
            for node, value in step["states"].items():
                current = escape(value)
                if previous is not None and previous[node] != value:
                    current = f"{escape(previous[node])} → {current}"
                states.append(f'<li><strong>{escape(node)}</strong> {current}</li>')
            previous = step["states"]
            count = step.get("count")
            count_label = f'<p>Logical broadcast requests so far <strong>{int(count)}</strong></p>' if count is not None else ""
            summary = f'<strong>{event}</strong><p>{caption}</p>{count_label}<ul class="node-states">{"".join(states)}</ul>'
            visual = sequence_graph(protocol, scenario["steps"], index) if protocol["slug"] == "two-phase-commit" else graph(protocol, step)
            frames.append(f'<figure data-step data-summary="{event}">{visual}<figcaption class="caption">{summary}</figcaption></figure>')
            items.append(f"<li>{summary}</li>")
        scenarios.append(f'<section data-trace-scenario="{key}" aria-label="{title}">{"".join(frames)}</section>')
        transcripts.append(f'<h3>{title}</h3><ol>{"".join(items)}</ol>')
    trace_note = protocol.get("traceOrigin", protocol.get("traceLabel",
        "Illustrative trace. The event descriptions distinguish a request, its delivery, and any state or report it produces."))
    trace_source = protocol.get("traceSource")
    trace_link = f" {source(revision, trace_source)}" if trace_source else ""
    return f"""<section class="trace" data-trace aria-labelledby="trace-heading">
<h2 id="trace-heading">Step through an exchange</h2>
<p class="note">{escape(trace_note)}{trace_link}</p>
<div class="trace-controls" data-controls hidden>
<label>Scenario <select data-scenario>{"".join(options)}</select></label>
<button type="button" data-back disabled>Back</button>
<button type="button" data-next>Next event</button>
<button type="button" data-replay>Replay</button>
<output data-count aria-live="polite"></output></div>
{"".join(scenarios)}
<details data-transcript><summary>Read the full trace as text</summary>{"".join(transcripts)}</details>
</section>"""


def job_link(receipt, label, job):
    return href(f"{REPO}/actions/runs/{receipt['run']}/job/{job}", label)


def evidence(protocol, receipts, stale, revision):
    earlier = receipts["revision"]
    checked_revision = href(f"{REPO}/commit/{earlier}", earlier[:9])
    lean = receipts["lean"]
    host = receipts["host"]
    lean_job = lean["jobs"].get(protocol["slug"])
    has_lean = lean_job and lean["result"] == "success"
    has_host = host["result"] == "success"
    parts = []
    if stale or not has_lean:
        parts.append("<li><strong>Lean source</strong> · No matching run recorded.</li>")
    if has_lean:
        label = "Earlier Lean check" if stale else "Lean checked"
        test = job_link(lean, "Per-protocol CI job", lean_job)
        result = "The job re-extracted Rust, checked the direct Lean model and built the Rust-linked proofs with the audited axiom allowlist."
        if not stale and revision != earlier:
            result += " The inputs selected by the Lean workflow are unchanged."
        parts.append(f"<li><strong>{label}</strong> · {test} on {checked_revision}. {result}</li>")
    if has_host:
        label = "Earlier host test" if stale else "Host test"
        result = job_link(host, "Rust CI job", host["job"])
        tests = ", ".join(source(revision, item) for item in protocol["tests"])
        parts.append(f"<li><strong>{label}</strong> · {result} ran {code(host['command'])} on {checked_revision}.</li>")
        parts.append(f"<li>Related fixtures in the catalog revision · {tests}</li>")
    else:
        parts.append("<li><strong>Host test</strong> · No matching run recorded.</li>")
    return f'<ul class="evidence">{"".join(parts)}</ul>'


def claim_panel(protocol, claim, declaration, revision, receipts_html):
    fields = [
        ("Property", escape(claim["property"])),
        ("Scope", escape(claim["scope"])),
        ("Quantifies over", escape(claim["quantifies"])),
        ("Observed event or unit", escape(claim["unit"])),
        ("Model assumptions", "<ul>" + "".join(f"<li>{escape(item)}</li>" for item in claim["assumptions"]) + "</ul>"),
        ("Deployment boundary", escape(claim["boundary"])),
        ("Witness or boundary case", escape(claim["witness"])),
    ]
    facts = "".join(f"<div><dt>{label}</dt><dd>{value}</dd></div>" for label, value in fields)
    theorem = href(source_url(revision, declaration.path, declaration.line), claim["theorem"])
    links = [theorem]
    if claim.get("source"):
        links.append(source(revision, claim["source"]))
    links.extend(source(revision, item) for item in protocol["entry"])
    context = ""
    if declaration.context:
        context = "<p>Surrounding Lean context</p><pre>" + code("\n".join(declaration.context)) + "</pre>"
    return f"""<article class="claim" id="{escape(claim['id'])}" tabindex="-1">
<h3>{escape(claim["title"])}</h3><p>{escape(claim["statement"])}</p>
<dl class="claim-fields">{facts}</dl><h4>Audit evidence</h4>{receipts_html}
<p class="source-list">{" · ".join(links)}</p>
<details><summary>Exact Lean statement</summary>{context}<pre>{code(declaration.statement)}</pre></details>
</article>"""


def details(protocol, revision, receipts, stale):
    slug, title, module = (protocol[key] for key in ("slug", "title", "proof"))
    declarations = audit(module)
    rust = href(source_url(revision, protocol["example"]), "Rust example folder")
    lean = href(source_url(revision, f"proofs/{module}"), "Lean proof folder")
    upstream = []
    for item in protocol.get("upstream", []):
        if not re.fullmatch(r"https://github\.com/ANRGUSC/(?:PyWiSim|espnow-protocols)/(?:blob|tree)/[0-9a-f]{40}/[\w./-]+", item["url"]):
            raise ValueError(f"{slug}: upstream sources must link to a pinned project revision")
        upstream.append(href(item["url"], item["label"]))
    upstream_html = " · ".join(upstream)
    if upstream_html:
        upstream_html = f"<p class=\"source-list\">{upstream_html}</p>"
    commit = href(f"{REPO}/commit/{revision}", revision[:9])
    evidence_html = evidence(protocol, receipts, stale, revision)
    selectors = []
    panels = []
    claimed = set()
    for claim in protocol["claims"]:
        name = claim["theorem"]
        if not name.startswith(module + "."):
            name = f"{module}.{name}"
        if name not in declarations:
            raise ValueError(f"{slug}: {name} must be listed in Check.lean")
        claim = {**claim, "theorem": name}
        claimed.add(name)
        selectors.append(href(f"#{claim['id']}", claim["title"], 'class="claim-link"'))
        panels.append(claim_panel(protocol, claim, declarations[name], revision, evidence_html))
    remaining = defaultdict(list)
    for name, declaration in declarations.items():
        if name not in claimed:
            link = href(source_url(revision, declaration.path, declaration.line), name)
            remaining[Path(declaration.path).name].append(f"<li>{link}</li>")
    index = "".join(f"<h3>{escape(file)}</h3><ul>{''.join(links)}</ul>" for file, links in sorted(remaining.items()))
    history = protocol.get("history")
    if history:
        history_html = f'<p>{escape(history["text"])} {href(history["url"], "Pinned PyWiSim example")}</p>'
    elif upstream:
        fixture = href(source_url(revision, f"fixtures/cohort/{slug}.json"), "Pinned conformance fixtures")
        contract = href(source_url(revision, f"proofs/{module}/README.md"), "Ranked theorem targets and open obligations")
        history_html = f'<p class="source-list">{fixture} · {contract}</p>'
    else:
        history_html = "<p>Open obligation. This page has no audited historical code counterpart.</p>"
    experiment = protocol.get("historicalEvidence")
    if experiment:
        old_source = href(experiment["url"], f"Wrapper source at {experiment['revision'][:9]}")
        history_html += f"<p><strong>Historical experiment</strong> · {escape(experiment['text'])} {old_source}.</p>"
    timing = source(revision, {"path": "proofs/verification-timings.md", "label": "Verification timings"})
    check = source(revision, {"path": f"proofs/{module}/Check.lean", "label": "Audited theorem list"})
    recipe = source(revision, {"path": "scripts/verify-protocol", "label": "Extraction and check recipe"})
    implementation = protocol.get("implementation", {})
    implementation_html = ""
    if implementation:
        layers = (("model", "Lean model"), ("rust", "Production Rust"), ("hardware", "ESP32 runtime"))
        rows = "".join(f"<div><dt>{label}</dt><dd>{escape(implementation[key])}</dd></div>" for key, label in layers)
        implementation_html = f'<dl class="claim-fields">{rows}</dl>'
    pseudo = protocol["pseudocode"]
    if isinstance(pseudo, list):
        pseudo = "\n".join(pseudo)
    background = protocol["background"]
    reference_items = "".join(f"<li>{href(item['url'], item['label'])}</li>" for item in background["sources"])
    return document(f"{title} | Protocol Rosetta", "../../", f"""
<nav class="breadcrumbs" aria-label="Breadcrumb">{href("../../", "All protocols")} <span aria-hidden="true">/</span> <span aria-current="page">{escape(title)}</span></nav>
<header class="protocol-heading"><h1>{escape(title)}</h1><p>{escape(protocol["rule"])}</p>
<p class="source-list">Source revision {commit} · {rust} · {lean} · {href("#background", "Background and references")}</p>{upstream_html}</header>
{trace(protocol, revision)}
<section class="claims" data-claims data-default="{escape(protocol['default'])}" aria-labelledby="guarantees">
<h2 id="guarantees">What does the proof guarantee?</h2>
<nav class="claim-nav" aria-label="Guarantee">{"".join(selectors)}</nav>
{"".join(panels)}</section>
<section class="representations"><h2>From protocol rule to checked code</h2>
<p>Operational pseudocode</p><pre>{code(pseudo)}</pre>
<p>Charon and {escape(protocol['extractor'])} translate the selected {escape(protocol['language'])} functions. Lean relates their output to the independent protocol model.</p>
{implementation_html}<p class="source-list">{" · ".join(source(revision, item) for item in protocol["entry"])} · {recipe}</p>
{history_html}
<details class="declaration-index audit"><summary>Additional audited declarations ({len(declarations) - len(claimed)})</summary>{index}</details>
<p class="source-list">{check} · {timing}</p>
<h3>Reproduce the checks</h3>
<p>On Linux, install the tools from the repository’s {href(source_url(revision, "README.md") + "#verify-the-rust-protocols-with-lean", "verification guide")}. Run these commands from the checkout.</p>
<pre>{code(f"bash scripts/verify-protocol {slug}" + chr(10) + f"cargo run --locked -p espnow-sim -- {slug}" + chr(10) + receipts["host"]["command"])}</pre>
</section>
<section class="representations" aria-labelledby="background">
<h2 id="background">Protocol background and references</h2>
<p>{escape(background["context"])}</p>
<ul>{reference_items}</ul>
</section>""")


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "target" / "rosetta-preview" / "espnow-protocols-rust")
    options = parser.parse_args()
    protocols = list(load_protocols())
    revision = git("rev-parse", "HEAD")
    receipts = json.loads(read("site/evidence.json"))
    earlier = receipts["revision"]
    dirty = set(git("status", "--porcelain", "--untracked-files=no").splitlines())
    stale = set(affected(earlier, revision))
    for protocol in protocols:
        path = f"protocols/{protocol['slug']}/"
        module_path = f"proofs/{protocol['proof']}/"
        if any(path in line or module_path in line or line[3:].startswith(("proofs/", "protocol-api/", "sim/", "espnow/", "examples/firmware/", "scripts/verify-protocol", ".github/workflows/lean.yml", "Cargo.")) for line in dirty):
            stale.add(protocol["slug"])
    output = options.output
    pages = {output / "index.html": home(protocols, revision)}
    for protocol in protocols:
        slug = protocol["slug"]
        pages[output / "protocols" / slug / "index.html"] = details(protocol, revision, receipts, slug in stale)
    for path, content in pages.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    assets = output / "assets"
    assets.mkdir(parents=True, exist_ok=True)
    for filename in ("style.css", "rosetta.js", "github-mark.svg", "anrg-logo.png"):
        (assets / filename).write_bytes((SITE / "assets" / filename).read_bytes())
    (output / "revision.json").write_text(json.dumps({"revision": revision,
        "protocols": [protocol["slug"] for protocol in protocols]}, indent=2) + "\n", encoding="utf-8")
    print(f"Built Protocol Rosetta with {len(protocols)} protocol pages at {output}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError) as error:
        raise SystemExit(f"Protocol Rosetta: {error}") from error
