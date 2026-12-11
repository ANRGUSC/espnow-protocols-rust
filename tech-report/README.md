# Technical report

[Compiled technical report](espnow-verification.pdf) and [LaTeX entry point](espnow-verification.tex). The report covers the [lineage and verified behavior of all 22 demos](cohort.tex), [proof case studies and evaluation](results.tex), [integration timing](cohort-timing.tex), and [references](references.tex). Each [Protocol Rosetta page](https://anrgusc.github.io/espnow-protocols-rust/) links to the papers, standards, and historical examples relevant to its demo. The [verification matrix](../docs/cohort/verification-matrix.json) identifies pinned code and jobs for the 15 later additions.

Run two passes of pdflatex from the paper directory to resolve citations and cross-references.

~~~sh
pdflatex -halt-on-error espnow-verification.tex
pdflatex -halt-on-error espnow-verification.tex
~~~
