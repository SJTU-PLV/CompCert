# Clight2Rust TASE-direct SCP extension

`main.tex` is the journal manuscript. `baseline-tase.tex` verifies that the
conference technical body survives the Elsevier migration independently of the
journal sections. Build with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The unchanged original source snapshot is retained only for audit; it is not
part of the build. See `tase-preservation-audit.md` for the precise boundary
between inherited text, necessary factual corrections, and journal additions.
