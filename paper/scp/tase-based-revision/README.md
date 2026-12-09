# Clight2Rust SCP TASE-based revision

This directory is a self-contained Elsevier LaTeX source tree for the
TASE-based journal revision. Build it with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The source requires a standard TeX Live installation with `elsarticle`, TikZ,
`listings`, `algorithm`, `algpseudocode`, `natbib`, and `cleveref`. Bibliography
data are in `references.bib`, `recent-ccfa-references.bib`, and
`tase-additional-references.bib`.

The original conference source remains unchanged at
`paper/clight2rustlight/main_final.tex`. The Markdown files in this directory
record section mapping, conference/journal contribution boundaries, technical
fidelity, and the remaining reuse-permission obligations. The raw performance
archive is intentionally not embedded in the source ZIP; it is a separate
reviewer-supplementary attachment.
