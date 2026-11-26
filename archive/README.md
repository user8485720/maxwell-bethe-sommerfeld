# Earlier project artifacts

The [final manuscript](../paper/maxwell-gaps.pdf) follows the route implemented in Lean. The files below preserve the development history. Their dates and statements reflect the stage at which they were written. The [supplement review](../audit/supplements.md) identifies which historical claims received separate computational checks and which extend beyond the formal theorem.

| Manuscript | Contents |
|---|---|
| [Continuous Maxwell](manuscripts/continuous-maxwell.pdf) · [TeX](manuscripts/continuous-maxwell.tex) | Early reduction to a weak scalar seed and a planar construction. The seed premise is discharged in the final proof. |
| [Three-dimensional counterexample](manuscripts/maxwell-3d-counterexample.pdf) · [TeX](manuscripts/maxwell-3d-counterexample.tex) | An earlier route to the diagonal seed and exploratory Galerkin comparisons. |
| [Verification manuscript](manuscripts/maxwell-verification.pdf) · [TeX](manuscripts/maxwell-verification.tex) | Auxiliary diagnostics, exact rational bounds and proposed extensions. |
| [Constructive manuscript](manuscripts/maxwell-constructive-proof.pdf) · [TeX](manuscripts/maxwell-constructive-proof.tex) | An alternative quantitative construction. The stated explicit period and scalar-cover bounds require their own argument. |
| [Window estimates](notes/window-upgrade.tex) and [regularity estimates](notes/regularity-upgrade.tex) | Original research fragments on stronger spectral-window and regularity estimates. |
| [Formalization snapshot](formalization-snapshot.zip) | The previously delivered source archive. The active, independently buildable Lean source is at the repository root. |

The [historical assembly script](working-sources/assemble-constructive.py) and the neighboring TeX fragments preserve the intermediate quantitative argument. The script reads the archived three-dimensional draft and emits the constructive manuscript to standard output. The following command reproduced the archived TeX byte for byte.

```sh
python3 archive/working-sources/assemble-constructive.py | cmp - archive/manuscripts/maxwell-constructive-proof.tex
```
