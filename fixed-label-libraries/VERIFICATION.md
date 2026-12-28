# Verification guide

[Research note](README.md) · [Snapshot](data.json) · [Python](verify.py) · [Lean](Note.lean) · [Axiom report](axioms.txt)

The reference point is [Paper II, Preprint 1.0](https://github.com/jtraverso/relative-domination-products-ii/tree/db4c465bb869d56bfec6e8a9d4f598453899dd96). The extra module imports `Optimized` and `Arbitrary` from that project. It is a separate client. The [frozen audit](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/AUDIT.txt) covers the original project. The [additional report](axioms.txt) covers the 15 declarations in this directory.

## Fast replay

Run in this directory with Python 3.10 or later. The first command needs only the standard library. The second also writes a witness file at a new path.

```sh
python3 -B verify.py
python3 -B verify.py --export witnesses.json
```

The verifier enumerates four-profile covers directly. Every tested system contains the base, so a shorter cover can always be padded to four profiles. For the alphabet it checks every subset against the conflict graph and checks the ranks of the maximal independent sets directly. For the two-mask domain it first records which subsets of rows can be covered by at most two or three base masks. A pair can lose rank through either individual mask plus three base masks, or both masks plus two base masks. The verifier tests containment on every surviving pair, using symmetry to skip the reverse ordering.

The verifier also reconstructs the catalog after its first 17 entries. It finds every rank-preserving mask that the base does not already supply. Among these masks it enumerates the singletons and the rank-preserving pairs whose members are incomparable under inclusion. It tries adding each missing row to each member in turn. The candidates for which every such change lowers the rank agree exactly with the 17 singletons and 210 pairs in the snapshot. This reconstruction checks the origin of the catalog. The Lean proof of the upper bound checks the whole two-mask domain directly.

All indices start at zero. In [data.json](data.json), `assignment` gives the entry supplying each original pair. The list `six` contains the selected pairs themselves. The list `anchors` gives 36 indices into `entries`. The array `libraries` follows the published order of the 36 libraries.

The optional export contains the 43 edges and two incidence tables. In `thirteen` the columns index the entries numbered 1, 3, 6, 8, 12, and 15 in that order. In `frontier` they index `libraries`. Each row of `incidence` lists all supplying columns. Each record in `incompatible` gives two input row indices and one short cover. Recomputed covers can differ from the published witnesses. The optional source comparison checks the published witnesses separately.

## Reproduce against Paper II

From this directory, choose a fresh path for the checkout. These commands use a POSIX shell, Git, Lean 4.26.0, and Mathlib v4.26.0. A fresh build includes the finite kernel reductions and can take considerable time.

```sh
NOTE="$PWD"
CHECKOUT="$(mktemp -d)/paper-ii"
git clone https://github.com/jtraverso/relative-domination-products-ii.git "$CHECKOUT"
git -C "$CHECKOUT" checkout --detach db4c465bb869d56bfec6e8a9d4f598453899dd96
L="$CHECKOUT/preprints/RELATIVE_DOMINATION/05_formalization/lean"
git -C "$CHECKOUT" rev-parse HEAD:preprints/RELATIVE_DOMINATION/05_formalization/lean
python3 -B verify.py --lean "$L"
cd "$L"
lake exe cache get
lake build Optimized Arbitrary
lake env lean -s96000 "$NOTE/Note.lean"
```

Expected Lean tree ID is `92a464f76a9a9050b81d2950a1617c92de4f7da8`. The source comparison reads the literal lists at this revision and the [244 JSON records](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/certificates.json). The parser is specific to this revision. Lean checks the mathematical implications, including the stock bound. The Python tests check finite data, containment, the printed tables, and witnesses.

## Where the claims are checked

Local names below belong to `Relative.LibraryNote`. The published modules use namespaces under `Relative`.

| Claim | Published dependency | Supplement |
|---|---|---|
| Rank and transfer by containment | [Frontier](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Frontier.lean), [Models](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Models.lean), [Arbitrary](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Arbitrary.lean) | `ofValid` |
| Six suppliers and 15 incompatible pairs | [Models](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Models.lean), [GOne](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/GOne.lean) | `grouping`, `sixUpper`, `fractionalSix` |
| Alphabet, 43 conflicts, 1,210 subsets, 17 maximal | [Alphabet](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Alphabet.lean) · `distinctPairs`, `classification`, `extend`, `antichain`, `productCensus`, `pairCriterion` | `inventory`, `concreteClashes` |
| 244 entries and 630 pairs | [Input](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Input.lean), [CompactLower](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/CompactLower.lean), [CompactUpper](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/CompactUpper.lean) | `inventory`, `entryScope` |
| Fractional bounds and unit weights | [Optimized](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Optimized.lean) · `Compact.fractional` | `packing`, `unitWeights`, `fractionalSix`, `fractionalThirtySix` |
| Optimality throughout the reduced domain | [PairBound](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/PairBound.lean), [CompactUpper](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/CompactUpper.lean) · `criterion` | `domainUpper`, `domainLower` |
| Triples differing in row 7 | [Arbitrary](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Arbitrary.lean) · `FreeFive.unrestricted` | `missed`, `failedPairTest`, `boundary` |

The original verification run compiled the client against existing project objects after comparison with the published source tree. The 15 axiom queries use only `propext`, `Classical.choice`, and `Quot.sound`. The fresh build above is a reproduction path. The weight statements use natural numerators and a common denominator. Taking a positive denominator interprets them over the nonnegative rationals.

ChatGPT/Codex assisted with the exposition, the two examples, the verification code, and the supplementary Lean proofs. Certo Math 0.40.0 independently replayed an exact rational LP certificate for the fixed 36 columns on 244 rows. The lower bound for arbitrary libraries follows from the packing proof. Reproduction of the note requires no optimizer.
