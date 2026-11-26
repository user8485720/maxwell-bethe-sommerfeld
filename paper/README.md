# Research manuscript

[Read the PDF](maxwell-gaps.pdf). The paper treats the whole-space Maxwell operator, the scalar seed, the finite insertion and the uniform limit. The two technical sections are in [seed.tex](seed.tex) and [insertion.tex](insertion.tex).

To rebuild the PDF with a local TeX Live installation, run from this directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error maxwell-gaps.tex
```

The [formal theorem](../Maxwell/Counterexample.lean) and [final audit](../audit/README.md) give the exact statement and verification record.
