# Lean companion · Relative domination in Cartesian products at ranks four and five

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 27, 2026**

[Manuscript](../01_manuscript/relative_domination_en.pdf) · [Root module](../05_formalization/lean/PaperII.lean) · [Full internal audit](../05_formalization/lean/AUDIT.txt) · [Build instructions](../05_formalization/lean/README.md)

The article has eleven numbered statements and four lettered auxiliary lemmas. This guide distinguishes the graph result, the universal inequalities for stocks, and the finite certificates used to prove them. All names in the last column are relative to the namespace **Relative**. The main source file for each result is linked in the middle column. The verification is internal. The association of prose with declarations is a mathematical reading of the statements.

| Result | What to check | Lean declarations |
|---|---|---|
| Theorem 1 | [Nine-row witness](../05_formalization/lean/Optimized.lean) inside a larger finite target. Only the witness has cardinality nine. The two specializations in Section 1 cover enlargement within the target and the full graph. | Saturation.nineWitness, PaperII.extendWitness, PaperII.fullProduct, System.representatives |
| Theorem 2 | [Symmetric incidence](../05_formalization/lean/Optimized.lean) on nine rows and [the fixed base](../05_formalization/lean/Arbitrary.lean) on eleven. The one-vertex graph supplies necessity. | PaperII.drawing, PaperII.decoded, System.nineCriterion, System.necessary, System.inheritBound, System.supportBound, FreeFive.unrestricted, FreeFive.indexed, PaperII.sixExterior, PaperII.indexedFive, FreeFive.arbitraryProduct, Compact.fiveLimit |
| Lemma 3 | [Minimal violation](../05_formalization/lean/Relative/Minimum.lean), [cut and private rows](../05_formalization/lean/Relative/Local.lean), [exterior replacement and edge deletion](../05_formalization/lean/Relative/Replace.lean). | Stock.minimal, Stock.cut, Stock.one, Stock.two, Stock.privateReal, Stock.replace, Stock.useful, System.localOK |
| Theorem 4 | [State and pair predicates](../05_formalization/lean/Relative/Universal.lean), [receiver pool](../05_formalization/lean/Relative/Table.lean), [simultaneous omissions](../05_formalization/lean/Relative/Repair.lean), and [recovery of missing colors](../05_formalization/lean/Relative/Projection.lean). | omissions, Plan.receiver, Plan.project, Table.applyTable, System.universal |
| Lemma 5 | [Physical packing](../05_formalization/lean/Relative/Physical.lean) specialized to three anchors. | Physical.count, Physical.misses, Physical.packing |
| Lemma 6 | [Complement argument](../05_formalization/lean/Relative/MidRank.lean) and [saturation](../05_formalization/lean/Relative/Saturation.lean). | Saturation.memberIff, Saturation.down, Saturation.twoMiss, Saturation.fillTail, Saturation.coreDual |
| Lemma 7 | [Nine-row reduction](../05_formalization/lean/Middle.lean) and [checked partition](../05_formalization/lean/PaperII.lean). The guard on the last matrix is part of the claim. | Saturation.nine, Saturation.threeIsolated, Saturation.layoutSize, Saturation.noIsolates, Saturation.twoIsolates, Saturation.rankThreeTail, Saturation.middleGate, Packets.Middle.listed, Packets.Middle.cover, Packets.Middle.survives, Packets.Middle.narrow, Saturation.finiteGate, PaperII.partition, PaperII.printedRows, PaperII.reduction |
| Lemma 8 | [Twenty-bit test](../05_formalization/lean/Relative/FreeWords.lean), [encoding](../05_formalization/lean/Relative/FreeSound.lean), and [four tight selections](../05_formalization/lean/Relative/FreeEdge.lean). | FreeFive.shortOK, FreeFive.check, FreeFive.sound, FreeFive.dominated, FreeFive.oneUpper, FreeFive.filled, FreeFive.tightCases, FreeFive.choice, FreeFive.pair |
| Theorem 9 | [Integral bound](../05_formalization/lean/StaticRules.lean), [exact fractional certificates](../05_formalization/lean/Relative/ReceptionWords.lean), and [double counting](../05_formalization/lean/Relative/ReceptionGap.lean). | AnchorTree.fourAny, AnchorTree.unrestricted, Reception.feasible, Reception.enough, Reception.costSum, Reception.attainable, Reception.count, Reception.optimal, Reception.inherited, baseOK, safeSound, PaperII.baseRank, PaperII.five, PaperII.strictGap |
| Lemma 10 | [General fixed allocations](../05_formalization/lean/Relative/ReceptionGap.lean) and the ceiling on the base. | Reception.liftReception, Reception.liftLimit |
| Corollary 11 | [Row repair](../05_formalization/lean/Relative/ProjectedCost.lean), [eleven rows](../05_formalization/lean/Arbitrary.lean), [nine rows and sharpness](../05_formalization/lean/Amplification.lean). | System.repaired, FreeFive.arbitraryRepair, repairFour, sharpRepair, PaperII.sharpBase, sharpFour, Four.works, Four.fourLimit, PaperII.four |

## Auxiliary lemmas and local checks

| Result | What to check | Lean declarations |
|---|---|---|
| Auxiliary Lemma A | [Two disjoint supported regions](../05_formalization/lean/Relative/ClosedBlocks.lean), one of them a singleton. | Saturation.twoBlocks, Saturation.cutBlock |
| Auxiliary Lemma B | [Pattern](../05_formalization/lean/Relative/GuardCost.lean) requires a supplier, a guard or clique, and a count on sets of fewer than four nonisolated real rows. See [the projection](../05_formalization/lean/Relative/GuardBound.lean). | Packets.guarded, Packets.mixed, Packets.paid |
| Auxiliary Lemma C | [The rank-three case](../05_formalization/lean/RankThreeTail.lean) and the [cycle and short tails](../05_formalization/lean/OneIsolate.lean). | Saturation.tailSeven, Eight.discharge, Eight.finish, Saturation.rankThreeTail, Saturation.emptyTail, Saturation.oneTail, Saturation.twoTail, Saturation.allRings |
| Auxiliary Lemma D | [Group budgets](../05_formalization/lean/Relative/Packets.lean). The link rule and cost-three check are supplied by the application. | Packets.Rule.linked, Packets.Rule.plan, Packets.Rule.project |

## Finite evidence and its scope

The three columns below separate the size of each actual binary tree, verification of the supplied tree, and the mathematical use of that verification. Each size function assigns 1 to a terminal and adds the sizes of both children at a cut. Table 1 counts leaves with multiplicity. The terminal obligations can concern all exterior families satisfying a condition even when the real incidence matrix is fixed.

| Test | Tree size | Verification and application |
|---|---|---|
| No real isolates | PaperII.realLeaves | NineCheck.checked, NineCheck.sound, OneBlock.recolor, Saturation.noIsolates |
| Seven tail rows | PaperII.tailLeaves | SevenTree.complete, Saturation.tailSeven |
| Eight tail rows | PaperII.eightLeaves | Eight.checked, Eight.discharge, Eight.finish |
| Empty tail | PaperII.guardLeaves | Packets.passed, Packets.sound, Saturation.emptyTail |
| One tail row | PaperII.shortLeaves | Packets.Short.passed, Packets.Short.sound, Saturation.oneTail |
| Two tail rows | PaperII.duoLeaves | Packets.Duo.passed, Packets.Duo.sound, Saturation.twoTail |
| Remaining cases | PaperII.middleLeaves | Packets.Middle.passed, Packets.Middle.sound, Packets.Middle.cover, PaperII.partition |

The eight-row matrix in Section 5 is the only remaining index after the partition, conditional on the hypotheses of Lemma 7. Its final proof uses the following declarations.

| Check | Source | Lean declarations |
|---|---|---|
| Forced suppliers | [Splits](../05_formalization/lean/Relative/MidSplit.lean) and [index 80](../05_formalization/lean/Relative/MidProof80.lean) | Packets.Middle.Position.forceTrace, Packets.Middle.Position.opposite, Packets.Middle.split80 |
| Pure columns | [Two-row test](../05_formalization/lean/Relative/LastLift.lean) and [display budget](../05_formalization/lean/Relative/ShelterPure.lean) | Packets.Middle.Position.lastCost, Packets.Shelter.choose, Packets.Shelter.Choice.purePaid |
| Exterior service | [Neighbor constraints](../05_formalization/lean/Relative/ShelterNear.lean) and [mixed columns](../05_formalization/lean/Relative/ShelterMixed.lean) | Packets.Shelter.Choice.unique, Packets.Shelter.Choice.noBoth, Packets.Shelter.Choice.nearPaid, Packets.Shelter.Choice.oneExt, Packets.Shelter.Choice.paid |
| Cost-three group | [Joint request bound](../05_formalization/lean/Relative/ShelterBound.lean) | Packets.Shelter.Choice.small, Packets.Shelter.bound, PaperII.nine |

## Reading the computer-assisted proof

* [FrameGraph](../05_formalization/lean/Relative/FrameGraph.lean) realizes a saturated frame as a graph with all exterior traces available. The construction indexes every possible trace, leaving unused vertices for absent traces isolated. This is where the intermediate finite graph claim with target rank exactly four enters. The proof of **System.nineCriterion** uses saturation to return to rank at least four. **System.supportBound** restricts an arbitrary right graph to the finite support and target set.
* [MidBranch](../05_formalization/lean/Relative/MidBranch.lean) defines the terminal checks on symmetric eight-row matrices. [MidSound](../05_formalization/lean/Relative/MidSound.lean) proves the implication from a passing tree for a maximal labeling. [MidCases](../05_formalization/lean/Relative/MidCases.lean) supplies the checked tree. The assertions at the leaves concern real incidences and implications on exterior traces. They do not impose a finite test set of right graphs.
* [MidNarrow](../05_formalization/lean/Relative/MidNarrow.lean) proves coverage of the index type. The 48 exclusions and 128 positive entries leave exactly index 80. [MidProof80](../05_formalization/lean/Relative/MidProof80.lean) first invokes the implications in [MidSplit](../05_formalization/lean/Relative/MidSplit.lean), then forces the two suppliers in Section 5. [LastLift](../05_formalization/lean/Relative/LastLift.lean) specializes the [four-color proof](../05_formalization/lean/Relative/ShelterBound.lean) to those suppliers. [Packets](../05_formalization/lean/Relative/Packets.lean) charges displays to disjoint groups of columns. This step only needs a total budget over each group.
* [FreeCheck](../05_formalization/lean/Relative/FreeCheck.lean) and [FreeFill](../05_formalization/lean/Relative/FreeFill.lean) verify the receiver choices in Section 6. [FreeDonor](../05_formalization/lean/Relative/FreeDonor.lean) and [FreePass](../05_formalization/lean/Relative/FreePass.lean) prove the witness condition against a union of donors. A library of additional exterior providers need not occur on a list of model libraries.

## Conventions that affect the statements

Figure 1 shows ordinary edges. **PaperII.drawing** adds the diagonal when comparing the drawings to closed-neighborhood masks. **PaperII.decoded** checks the six exterior traces and four reception blocks. In Corollary 11, **PaperII.sharpBase** uses real rows 1 and 7 and exterior masks 1040 and 576. The selected stock uses no exterior copy of a real profile.

In the eleven-row list model the exterior predicate permits copies of the real masks. Replacing a copy by the real provider preserves horizontal service and can only add vertical service. The auxiliary **FreeFive.indexed** assumes all 17 masks have exterior representatives. For the exact printed statement use [**PaperII.indexedFive**](../05_formalization/lean/PaperII.lean). Its proof uses **PaperII.sixExterior** to assign each real mask to a real row and only the other six to exterior labels. Taking images and unions can only decrease cardinality. The upper witness uses real rows 0, 1, and 7 and exterior masks 1040 and 576. If the six fixed masks are merely used to test rank and are absent as providers, only the sufficient direction is asserted by **FreeFive.bound**.

The fractional program uses positive common denominators. A numerator of several units is represented by that many copies of a test set. The dual count is over a list of selections, so the two occurrences of the singleton at provider 10 are intentional. Additional providers preserve the upper bound. Equality is asserted only on the original base.



## What requires computation

The witness reduction, normalization, projection criterion, saturation identities, counting arguments, and row repair are general proofs. For nine rows the proof also needs the checked branching trees, coloring rules, and catalog implications. For eleven rows it needs the exceptional-state and receiver tests, the cover test, and both reception counts. The kernel checks the finite evaluations, including those using `decide +kernel`, as part of the Lean proofs. Auxiliary searches and the separate Certo check do not supply premises. The arithmetic and name checks in the consistency script do not by themselves verify the prose.
