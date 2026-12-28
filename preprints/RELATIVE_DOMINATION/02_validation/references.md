# Bibliographic review · December 27, 2026

**PASS for the scope and citations of Preprint 1.0.** The comparison concerns two relative one-column criteria and a separation on one specified test domain. The survey included searches for relative domination and nine-row witnesses, domination number four, partial targets, constant-one projections, and fractional fair reception with value 39/8 in journal records, arXiv, and aiXiv. No identical pair of relative criteria or matching separation was identified in the sources examined. This is a bounded literature review. Priority, completeness of the indexes, correctness of external proofs, and independent review are outside its scope.

## Sources and decisions

| Reference | Basis of comparison | Effect on this paper |
|---|---|---|
| [1] [Traverso Gianini](https://github.com/jtraverso/two-domination-demands) | Paper I, Theorem 1. The official repository was checked directly. The DOI resolver could not be confirmed, so the citation uses the repository. | Two demands on disjoint pairs motivate the series. Paper II builds a single rectangle from scratch. |
| [2] [Vizing](https://www.mathnet.ru/eng/rm5685) | Original 1968 article. The printed pagination is that of the Russian edition. | The conjecture is the full-target motivation. |
| [3] [Brešar et al.](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf) | Survey, Corollary 3.2, Section 4, and Theorem 6.4 | Classical results and packing terminology. |
| [4], [5], [13] | Brešar (2001), Sun (2004), and the [2015 proof by Brešar](https://doi.org/10.37236/5182). Historical attribution checked against the survey and the journal record. | The first treats two factors of domination number three. The latter two treat one such factor. No assertion about an error in an earlier proof is needed. |
| [6] Hartnell and Rall | Packing condition in the survey, Corollary 3.2 | The manuscript uses three separated target rows. The minimum may use exterior providers. |
| [7] [Brešar and Rall](https://doi.org/10.1002/jgt.20366) | Fair reception and the survey's reception inequality | The integral test restricts the blocks to target rows and tests all providers. |
| [8] [Brešar et al.](https://doi.org/10.7151/dmgt.2293) | Colored cells and projection counting | No priority claim for coloring or projection. |
| [9] [Yu](https://aixiv.online/pdf/2612.06076) | Full text, Section 1.2, page 2 | Partial targets with centers anywhere already occur. No global approximation claim. |
| [10] [Wu and Peng](https://aixiv.online/abs/2612.03119) | Abstract checked directly. It describes capacities and monotone palettes. | Theorem 4 allows a choice after seeing neighbors. Lemma 10 only bounds a fixed split of horizontal and vertical service. No barrier to the general projection framework is claimed. |
| [11] [Han](https://aixiv.online/abs/2611.03001) | Abstract checked directly. It gives the order-eleven result at domination number four and the program for independent decisions. Doublet also credits the order-eleven result. | Theorem 9 defines its own rational program with eleven target rows and seventeen providers. It does not bound a program using arbitrary ambient test sets. |
| [12] [Doublet](https://aixiv.online/pdf/2612.06628) | Full text, Theorems 1.1 and 1.3 | The bound 16 applies when both domination numbers are at least four. The coefficient-four statement assumes domination number four and order at most twelve. Our full-target consequence instead assumes a nine-row witness and places no limit on ambient order. No improvement of the order threshold is claimed. |

The four aiXiv records were accessible. Repeat retrieval of the external full texts of [10] and [11] failed. The manuscript omits unconfirmed section and proposition locators for those two papers. Its comparisons use facts visible in the records. Neither external argument is a premise of the Lean proofs.

## Boundaries of the comparison

For nine rows the surrounding target may be larger and the other vertices remain available as centers. For eleven rows the real matrix is fixed and new exterior traces may be arbitrary subject to the rank test. The upper bound on reception persists under extensions. Attainment is claimed on the base only. The thirteen-library classification and the mixed and dense graph families are outside the manuscript.
