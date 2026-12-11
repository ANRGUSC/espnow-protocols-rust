"use strict";

for (const trace of document.querySelectorAll("[data-trace]")) {
  const controls = trace.querySelector("[data-controls]");
  const select = trace.querySelector("[data-scenario]");
  const back = trace.querySelector("[data-back]");
  const next = trace.querySelector("[data-next]");
  const replay = trace.querySelector("[data-replay]");
  const count = trace.querySelector("[data-count]");
  const scenarios = [...trace.querySelectorAll("[data-trace-scenario]")].map(section => ({
    section,
    steps: [...section.querySelectorAll("[data-step]")],
  }));

  let scenario = scenarios[0];
  let index = 0;

  function render() {
    for (const entry of scenarios) {
      entry.section.hidden = entry !== scenario;
      entry.steps.forEach((step, position) => {
        step.hidden = position !== index;
      });
    }

    const step = scenario.steps[index];
    const previouslyFocused = document.activeElement;
    back.disabled = index === 0;
    next.disabled = index === scenario.steps.length - 1;
    if (previouslyFocused === back && back.disabled) next.focus();
    if (previouslyFocused === next && next.disabled) replay.focus();

    const position = `Event ${index + 1} of ${scenario.steps.length}`;
    const summary = step.dataset.summary?.trim();
    count.textContent = summary ? `${position} · ${summary}` : position;
  }

  back.addEventListener("click", () => {
    index = Math.max(0, index - 1);
    render();
  });
  next.addEventListener("click", () => {
    index = Math.min(scenario.steps.length - 1, index + 1);
    render();
  });
  replay.addEventListener("click", () => {
    index = 0;
    render();
  });
  if (select) {
    const selectScenario = () => {
      scenario = scenarios.find(entry => entry.section.dataset.traceScenario === select.value) ?? scenarios[0];
      index = 0;
      render();
    };
    select.addEventListener("change", selectScenario);
    selectScenario();
  } else {
    render();
  }
  controls.hidden = false;
}

for (const chooser of document.querySelectorAll("[data-claims]")) {
  const links = [...chooser.querySelectorAll(".claim-link[href^='#']")];
  const claims = [...chooser.querySelectorAll(".claim[id]")];

  function showClaim(hash = location.hash) {
    const target = document.getElementById(hash.slice(1));
    const fragmentClaim = target?.closest(".claim[id]");
    const selected = claims.includes(fragmentClaim) ? fragmentClaim.id : chooser.dataset.default;

    for (const claim of claims) claim.hidden = claim.id !== selected;
    for (const link of links) {
      if (link.hash === `#${selected}`) link.setAttribute("aria-current", "true");
      else link.removeAttribute("aria-current");
    }
  }

  chooser.addEventListener("click", event => {
    const link = event.target.closest(".claim-link[href^='#']");
    if (!link || event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey
        || event.altKey || event.shiftKey) return;

    // Reveal the fragment destination before the browser performs its native jump.
    showClaim(link.hash);
  });

  for (const [index, link] of links.entries()) {
    link.addEventListener("keydown", event => {
      const offsets = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 };
      let focus = offsets[event.key] === undefined ? undefined : index + offsets[event.key];
      if (event.key === "Home") focus = 0;
      if (event.key === "End") focus = links.length - 1;
      if (focus === undefined) return;

      event.preventDefault();
      links[(focus + links.length) % links.length].focus();
    });
  }

  window.addEventListener("hashchange", () => {
    showClaim();
    // Back or Forward may restore a fragment while its claim is still hidden.
    const fragment = document.getElementById(location.hash.slice(1));
    if (fragment?.closest(".claim[id]")) fragment.scrollIntoView();
  });
  showClaim();
}

// Print exact statements and audit details even when their disclosure is closed.
let openedForPrint = [];
window.addEventListener("beforeprint", () => {
  openedForPrint = [...document.querySelectorAll(".claims details:not([open]), .declaration-index:not([open])")];
  for (const disclosure of openedForPrint) disclosure.open = true;
});
window.addEventListener("afterprint", () => {
  for (const disclosure of openedForPrint) disclosure.open = false;
  openedForPrint = [];
});
