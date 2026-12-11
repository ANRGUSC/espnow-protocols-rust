#!/usr/bin/env python3
"""Check generated Protocol Rosetta routes, assets, and anchors as a Pages project site."""

import argparse
from collections import Counter
from html.parser import HTMLParser
import json
from pathlib import Path, PurePosixPath
import re
from urllib.parse import unquote, urljoin, urlsplit


PROJECT_PREFIX = "/espnow-protocols-rust/"
PROJECT_HOST = "anrgusc.github.io"
REPO_ROOT = Path(__file__).resolve().parents[1]


class Document(HTMLParser):
    def __init__(self, path: Path):
        super().__init__()
        self.ids: Counter[str] = Counter()
        self.links: list[tuple[int, str]] = []
        self.errors: list[str] = []
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]):
        line, _ = self.getpos()
        for key, value in attrs:
            if key == "id":
                if not value or any(char.isspace() for char in value):
                    self.errors.append(f"line {line} has an invalid id {value!r}")
                else:
                    self.ids[value] += 1
            elif key in {"href", "src", "xlink:href"}:
                if tag == "base":
                    self.errors.append(f"line {line} uses a base URL that changes relative links")
                elif not value:
                    self.errors.append(f"line {line} has an empty {key} attribute")
                else:
                    self.links.append((line, value))


def check_site(output: Path, revision: str | None = None) -> list[str]:
    expected_pages = {"index.html"}
    expected_pages.update(
        f"protocols/{manifest.parent.name}/index.html"
        for manifest in (REPO_ROOT / "protocols").glob("*/Cargo.toml")
    )
    documents = {
        path.relative_to(output).as_posix(): Document(path)
        for path in sorted(output.rglob("*.html"))
    }
    errors = [f"Missing page {name}" for name in sorted(expected_pages - documents.keys())]
    errors.extend(f"Unexpected page {name}" for name in sorted(documents.keys() - expected_pages))
    try:
        record = json.loads((output / "revision.json").read_text(encoding="utf-8"))
        if not re.fullmatch(r"[0-9a-f]{40}", record["revision"]) or (revision and record["revision"] != revision):
            errors.append("revision.json does not identify the expected source revision")
        routes = {f"protocols/{slug}/index.html" for slug in record["protocols"]}
        if routes != expected_pages - {"index.html"} or len(routes) != len(record["protocols"]):
            errors.append("revision.json does not list exactly the generated protocols")
    except (OSError, ValueError, KeyError, TypeError) as failure:
        errors.append(f"Invalid revision.json {failure}")

    background_path = REPO_ROOT / "site" / "protocol-background.json"
    background = json.loads(background_path.read_text(encoding="utf-8"))
    for slug, entry in background.items():
        page = f"protocols/{slug}/index.html"
        if page not in documents:
            continue
        document = documents[page]
        if document.ids["background"] != 1:
            errors.append(f"{page} must have one protocol background section")
        links = {link for _, link in document.links}
        for item in entry["sources"]:
            if item["url"] not in links:
                errors.append(f"{page} is missing background reference {item['url']}")

    for page, document in documents.items():
        errors.extend(f"{page} {message}" for message in document.errors)
        for anchor, count in document.ids.items():
            if count > 1:
                errors.append(f"{page} contains {count} copies of id {anchor!r}")
        is_index = page.endswith("/index.html") or page == "index.html"
        page_route = page.removesuffix("index.html") if is_index else page
        context = f"https://{PROJECT_HOST}{PROJECT_PREFIX}{page_route}"
        for line, link in document.links:
            resolved = urlsplit(urljoin(context, link))
            if resolved.scheme not in {"http", "https"} or resolved.netloc != PROJECT_HOST:
                continue
            location = f"{page}:{line} ({link!r})"
            url_path = unquote(resolved.path)
            if not url_path.startswith(PROJECT_PREFIX):
                errors.append(f"{location} resolves outside the project prefix")
                continue
            relative = url_path.removeprefix(PROJECT_PREFIX)
            path = PurePosixPath(relative)
            if path.is_absolute() or ".." in path.parts or "\\" in relative or "\x00" in relative:
                errors.append(f"{location} resolves to an invalid site path")
                continue
            destination = output / path
            if url_path.endswith("/"):
                destination /= "index.html"
            if not destination.is_file():
                errors.append(f"{location} does not resolve to a generated file")
                continue
            anchor = unquote(resolved.fragment)
            if anchor and destination.suffix == ".html":
                dest_path = destination.relative_to(output).as_posix()
                if anchor not in documents[dest_path].ids:
                    errors.append(f"{location} does not resolve to an anchor in {dest_path}")
    return errors


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory containing the generated index.html")
    parser.add_argument("--revision", help="expected Git revision in the public deployment marker")
    args = parser.parse_args()
    errors = check_site(args.output, args.revision)
    if errors:
        parser.exit(1, "\n".join(errors) + "\n")
    print(f"Validated routes, assets and internal anchors under {PROJECT_PREFIX}")


if __name__ == "__main__":
    main()
