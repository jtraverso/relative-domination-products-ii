# Verification record · Preprint 1.0

**Preprint 1.0 · December 27, 2026.** Internal checks passed. This record does not claim independent peer review or exhaustive bibliographic priority.

| Check | Scope and evidence |
|---|---|
| Mathematical correspondence | [11 numbered results and four auxiliary lemmas](../preprints/RELATIVE_DOMINATION/02_validation/mathematical-review.md), [138 Lean signatures](../preprints/RELATIVE_DOMINATION/02_validation/lean/signatures.txt) |
| Kernel and dependencies | [280 modules and 2,258 theorem queries](../preprints/RELATIVE_DOMINATION/02_validation/lean/checking-axioms.log), with only propext, Classical.choice, and Quot.sound. [Incremental build details](../preprints/RELATIVE_DOMINATION/02_validation/provenance.md) |
| Finite data | [Tree counts, implications, and source files](../preprints/RELATIVE_DOMINATION/02_validation/MANUSCRIPT-COVERAGE.md). The proof includes the conditional reduction and the last case. |
| Witnesses | [Both ranks, both repairs, and reception](../preprints/RELATIVE_DOMINATION/02_validation/witness.log). [Certo Math](../preprints/RELATIVE_DOMINATION/03_reproducibility/certo/replay.txt) verifies the restricted optimum. |
| Bibliography | [13 cited records and overlap decisions](../preprints/RELATIVE_DOMINATION/02_validation/references.md). Citations to Han and Wu–Peng are limited to the verified records. |
| Production | [Typesetting](../preprints/RELATIVE_DOMINATION/02_validation/typesetting.json) and [editorial review](../preprints/RELATIVE_DOMINATION/02_validation/editorial.md). The manuscript has 19 pages. Each Lean companion has two. |

## Formal companion

The [frozen proof project](../preprints/RELATIVE_DOMINATION/05_formalization/FREEZE.md) retains its original archive digest. Both guides specify the roles of sixExterior and indexedFive in Theorem 2(2). A fresh incremental replay reproduced the axiom log and the 138 signatures exactly. No clean rebuild is claimed for this editorial pass.

## Corollary 11

The ninth real mask is 256. An earlier count edit changed the printed value to 258 while the Lean data retained 256. The new [cross-check](../preprints/RELATIVE_DOMINATION/03_reproducibility/masks.py) reads the two printed lists and the Lean definitions. It rejects the earlier value. The [standalone Lean check](../preprints/RELATIVE_DOMINATION/02_validation/lean/Corollary11.lean) verifies symmetry, the forced singleton, the four-row size bound, the absence of complementary masks, the impossibility of covering the other eight rows with two profiles, and the four-provider cover. It also checks the single missed row. These checks run outside the frozen project. The frozen candidate was checked with Poppler. For the edition with the DOI, Tectonic (XeTeX) produced the PDF and PyMuPDF extracted the printed masks for comparison with Lean.
