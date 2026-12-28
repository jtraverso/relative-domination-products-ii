# Relative domination in Cartesian products at ranks four and five

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 27, 2026**

[github.com/jtraverso/relative-domination-products-ii](https://github.com/jtraverso/relative-domination-products-ii) · [alphaXiv](https://www.alphaxiv.org/abs/2612.relative-domination-cartesian-products) · [DOI 10.5281/zenodo.25701212](https://doi.org/10.5281/zenodo.25701212)

The version DOI is reserved. The Zenodo record will resolve after deposit.

**Domination in Cartesian Products · Paper II** · [Paper I](https://github.com/jtraverso/two-domination-demands) · [Verification record](publication/AUDIT.md)

Suppose nine specified vertices need at least four centers. Covering those vertices in every column of a finite set $R$ costs at least $4\gamma_H(R)$ placements, even when the centers can lie outside the specified rows. The result also applies inside a larger target rectangle.

For a fixed eleven-row system, adding exterior providers preserves coefficient five exactly when the one-column covering number stays five. On the original system, integral reception, fractional reception, and the optimal product coefficient give three different values.

$$
4 < \frac{39}{8} < 5.
$$

The comparison uses tests supported on the target rows. It leaves the general conjecture of Vizing open.

## Read the paper / Leer el artículo

| Document | PDF | Markdown | LaTeX |
|---|---|---|---|
| Paper II · American English | [PDF](preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.pdf) | [Text](preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.md) | [Source](preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.tex) |
| Lean companion | [PDF](preprints/RELATIVE_DOMINATION/05_formalization/companion_en.pdf) | [Text](preprints/RELATIVE_DOMINATION/05_formalization/companion_en.md) | [Source](preprints/RELATIVE_DOMINATION/05_formalization/companion_en.tex) |
| Guía de Lean en español | [PDF](preprints/RELATIVE_DOMINATION/05_formalization/companion_es.pdf) | [Texto](preprints/RELATIVE_DOMINATION/05_formalization/companion_es.md) | [Fuente](preprints/RELATIVE_DOMINATION/05_formalization/companion_es.tex) |

The article is in American English. A full Spanish translation is pending. Both guides refer to the same [frozen Lean project](preprints/RELATIVE_DOMINATION/05_formalization/FREEZE.md).

## Check the proofs

Begin with the [statement map](preprints/RELATIVE_DOMINATION/02_validation/MANUSCRIPT-COVERAGE.md) and [mathematical review](preprints/RELATIVE_DOMINATION/02_validation/mathematical-review.md). The [root module](preprints/RELATIVE_DOMINATION/05_formalization/lean/PaperII.lean) imports the proofs. For the exact indexed version of Theorem 2(2), see its last two theorems. The [bibliographic review](preprints/RELATIVE_DOMINATION/02_validation/references.md) records the overlap with previous work.

Run the following from the repository root with Python 3.10 or later.

```sh
python3 -B scripts/verify_release.py
```

This checks the saved evidence, integrity, and finite examples. For a new kernel build follow the [Lean instructions](preprints/RELATIVE_DOMINATION/05_formalization/lean/README.md). A separate [Lean ZIP](preprints/RELATIVE_DOMINATION/05_formalization/relative-domination-lean-v1.0.zip) includes all local source and input files.

[Repository structure](REPOSITORY_STRUCTURE.md) · [Citation](CITATION.md) · [Licenses](LICENSE.md) · [Attribution](NOTICE.md) · [Changes](RELEASE_NOTES.md)
