# Technical report

[Compiled technical report](espnow-verification.pdf) and [LaTeX entry point](espnow-verification.tex). The report source also includes [results](results.tex) and [references](references.tex).

Run two passes of pdflatex from the paper directory to resolve citations and cross-references.

~~~sh
pdflatex -halt-on-error espnow-verification.tex
pdflatex -halt-on-error espnow-verification.tex
~~~
