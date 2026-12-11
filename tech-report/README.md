# Technical report

[Compiled technical report](espnow-verification.pdf) and [LaTeX entry point](espnow-verification.tex). The report source also includes the [historical results](results.tex), [15-protocol expansion](cohort.tex), [timing table](cohort-timing.tex), and [references](references.tex). Use the [verification matrix](../docs/cohort/verification-matrix.json) to find pinned code and jobs for each addition, or browse the [interactive catalog](https://anrgusc.github.io/espnow-protocols-rust/).

Run two passes of pdflatex from the paper directory to resolve citations and cross-references.

~~~sh
pdflatex -halt-on-error espnow-verification.tex
pdflatex -halt-on-error espnow-verification.tex
~~~
