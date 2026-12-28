# Formal companion to “Relative domination in Cartesian products at ranks four and five”

**Domination in Cartesian Products · Paper II · Preprint 1.0**

Juan Pablo Traverso Gianini · December 27, 2026

## Where to begin

Start with `lean/PaperII.lean`. The detailed crosswalk in `02_validation/MANUSCRIPT-COVERAGE.md` gives the source files and declarations for each claim. Names below omit the namespace `Relative`. For the exact statements see `02_validation/lean/signatures.txt`.

### Two one-column tests

**Theorem 1.** The nine rows in `Saturation.nineWitness` form a subset of the target. The minimum defining relative domination ranges over the ambient vertices. The variants `PaperII.extendWitness` and `PaperII.fullProduct` record the size requirement for enlarging a smaller witness and the ordinary domination consequence, respectively.

**Theorem 2(1).** Read `System.nineCriterion` for symmetric real profiles.

**Theorem 2(2).** For eleven rows, `PaperII.indexedFive` states both the lower test and existence of a cover of cost five. The provider type can be infinite. A real label in the one-column test counts once, even though in the product it can also serve adjacent columns.

The distinction between labels and masks matters here. The older auxiliary result `FreeFive.indexed` asks for exterior representatives of every base mask. `PaperII.sixExterior` proves that coefficient five is equivalent to a lower bound of five on every one-column cover. The first eleven masks can use real rows. Only six exterior representatives are needed. A short list covering the remaining rows would give a one-column cover by taking its image in the disjoint union of the label types. Repetitions can only reduce the cost.

### How the projection is paid for

**Lemma 3 and Theorem 4.** In `Stock.cut`, take the whole closed neighborhood, including the column itself. In `Table.Pass`, the size inequality becomes equality by exceptionality. Taking the required colors as the neighboring set gives the nonempty intersection condition. In the local test a single missing row must escape every possible donor of the color. The donor can change with the receiving column.

**Lemmas 5–7.** Specialize `Physical.packing` to three rows. The complement identity `Saturation.coreDual` controls the single isolate. For the reduction use `PaperII.reduction` together with `Packets.Middle.split80`. The first is conditional. The second proves the outstanding case under precisely its incidence hypotheses.

## What the finite proofs check

**Auxiliary Lemmas A–D.** A closed supported region is a nonempty trace containing every real profile centered there. A protected class has an internal row or is a clique. For one isolate the tail condition, short tails, and the cycle are alternative sufficient conditions. The last exchange groups columns by a common recipient. Only the sum of the costs within a group must pay for its displays. In a group of cost three both retained sets must be empty.

The seven trees branch on real incidence data. Their terminal implications still quantify over the admissible exterior traces. The 177 catalog indices split into 48 exclusions, 128 proved cases, and the last matrix. The number of leaves does not count graph isomorphism classes.

**Lemma 8.** The twenty bits record nine real choices and eleven exterior union bits. The finite exclusion test can keep extra words. Each genuine state survives it. For the nineteen masks, `FreeFive.dominated` gives coverage and `FreeFive.receivers` checks the palette. The real slot ranges over eleven indices with a guard restricting selected rows to the first nine.

### Reading the separation and the repair term

**Theorem 9.** A test set may occur several times. Each occurrence has weight one eighth. The primal proof checks selections of providers. The dual proof checks nonempty row subsets. The singleton at provider 10 occurs twice in the dual list. Its multiplicity contributes to both coverage and cost. Adding providers preserves the upper bound, while equality is asserted on the base.

**Lemma 10.** In `Reception.liftReception` each provider has a fixed horizontal set and a fixed tag set. The denominator is a positive integer. The argument does not bound a rule that changes the omission after inspecting neighbors.

**Corollary 11.** In `System.repaired` the failed columns depend on the row. Repair takes a union of placements, so overlaps only help. On an edgeless right graph the two sharp examples have one missed row per target. The eleven-row stock in `PaperII.sharpBase` uses real providers 1 and 7.

### Reproduction

Run `lake env python3 -B audit.py --all` in the configured Lean directory. The frozen project is in `relative-domination-lean-v1.0.zip`. The incremental audit covers 2,258 theorem declarations in 280 modules. Checking axioms and reading the mathematical correspondence are separate tasks. The optional optimization certificate covers only the displayed supports.
