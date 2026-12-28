# How many rank-five libraries suffice?

**Juan Pablo Traverso Gianini** · Research note · December 27, 2026

[Domination in Cartesian Products, Paper II](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.md) · [Finite data](data.json) · [Lean proofs](Note.lean) · [Verification](VERIFICATION.md)

Before the unrestricted rank test in Paper II, one way to prove the product bound was to find a small list of rank-five libraries and prove the bound once for each library. Any example whose added profiles fit inside a single library could then reuse its proof. How short could that list be?

The search began with thirteen examples, each adding two exterior profiles to the same eleven-row system. It later grew into a catalog of 244 requests. With the row labels fixed, **six libraries** suffice for the thirteen examples and **36** for the catalog. Both numbers are optimal, even with fractional weights and complete freedom to choose the rank-five libraries.

## What a library supplies

Number the rows from 0 through 10. A mask is the sum of $2^i$ over the rows it contains. In a column, a placement covers its profile. In each neighboring column, a real placement also covers its own row. Exterior placements have no such effect. The base $B$ consists of the following profiles.

| Providers | Masks |
|---|---|
| Real, in row order | 15, 39, 7, 25, 24, 98, 96, 384, 384, 512, 1024 |
| Fixed exterior | 640, 1280, 1040, 576, 193, 316 |

A library $L$ lists additional exterior profiles. Write $r(L)$ for the minimum number of profiles in $B\cup L$ covering all eleven rows. The five base masks $15,39,384,1040,576$ do this, so ruling out a cover of size four proves $r(L)=5$.

Write $Y\preceq L$ if every mask in $Y$ is contained in a single member of $B\cup L$. Different masks may use different suppliers, all in the same enlarged system. For example, $109$ supplies $69$ because $\{0,2,6\}\subseteq\{0,2,3,5,6\}$. The labels stay fixed throughout.

Replacing each added placement by its supplier preserves coverage. Coincident placements can be merged. Thus a lower bound on cost for $L$ transfers to $Y$. In particular, for a finite right graph $H$ and target columns $R$, the bound of interest is $|S|\ge 5\gamma_H(R)$, where $\gamma_H(R)$ counts the fewest closed neighborhoods covering $R$. Paper II establishes this bound for all feasible stocks exactly when the rank is five. The optimization here counts how many rank-five libraries supply the requested systems.

## One lower bound for both collections

Call two requests incompatible if the base and their combined additions cover all rows with at most four profiles. Any library supplying both would carry a cover of size at most four after substitution. It would lose rank five.

Choose $m$ pairwise incompatible requests $A_i$. Give each candidate library $L_z$ a nonnegative rational weight $w_z/d$, using a common positive denominator. Each request must receive total weight at least one from libraries supplying it. Summing just the $m$ constraints gives

$$
md \le \sum_z w_z\,\bigl|\{i:A_i\preceq L_z\}\bigr| \le \sum_z w_z.
$$

The last inequality holds because each library supplies at most one selected request. The sum ranges over any finite family of rank-five libraries, including libraries outside the input collection. If $m$ libraries cover the collection, assigning each weight one attains the lower bound and settles both the integral and fractional optima.

## Thirteen requests

Each row shows one of the six chosen libraries and the requests it supplies. These libraries are six of the 17 maximal sublibraries described in the next section. Entry numbers start at zero in the [catalog](data.json). The six **bold pairs** give the lower bound.

| Entry | Library (added masks) | Requests |
|---:|---|---|
| 1 | 109, 236, 237, 453, 469, 581 | **(237, 469)**, (237, 581) |
| 3 | 109, 236, 237, 549, 553, 581, 1068, 1312, 1320 | **(237, 549)**, (549, 1320) |
| 6 | 109, 549, 553, 581, 837, 853 | **(109, 853)**, (553, 853) |
| 8 | 234, 236, 470 | **(234, 470)**, (236, 470) |
| 12 | 295, 311, 453, 581, 837, 1312 | **(311, 1312)** |
| 15 | 295, 453, 581, 837, 1068, 1312, 1320 | **(295, 1320)**, (453, 1068), (453, 1320), (837, 1320) |

Entry 8 supplies both requests in its row because they share $470$ and the library also contains $234$ and $236$. Why can't entries 6 and 8 be replaced by a single rank-five library? Combining their bold requests $(109,853)$ and $(234,470)$ with the base makes $15,1024,853,234$ available. These four masks cover all eleven rows. The [six-request certificate](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Models.lean) checks all 15 such incompatibilities among the bold pairs.

## When pairs settle the whole library

The thirteen requests use the following alphabet of 17 distinct added masks.

$$
\{109,234,236,237,295,311,453,469,470,549,553,581,837,853,1068,1312,1320\}.
$$

Join two masks when adding them together drops the rank below five. For example, $109$ and $295$ complete a cover with $640$ and $1040$. The graph has **43 edges**. Each individual mask preserves rank five.

Why can one ignore possible conflicts among three or four masks here? The [finite check](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/Alphabet.lean) shows that every subset either contains an edge or lies inside one of the first 17 entries. Each of those entries has rank five, and none contains another. Hence the independent sets are exactly the admissible sublibraries. There are **1,210**, including the empty set, and **17** are inclusion-maximal. These counts use ordinary set inclusion. A supplier may contain a requested mask strictly, so counting maximal sets alone does not solve the optimization.

## From 244 entries to a whole class

The first 17 entries are the maximal sublibraries of the alphabet. To build the rest of the catalog, the search ranged over **all $2^{11}$ subsets of the eleven rows** as possible exterior profiles. It discarded masks already supplied by the base and kept only additions that preserve rank five. For a pair, neither mask may contain the other.

The search kept a candidate only if adding any missing row to any one of its masks would lower the rank. This gives 17 singletons and 210 unordered pairs. For example, the pair $(23,1036)$ uses two masks outside the alphabet. The three groups account for $17+17+210=244$ entries.

The [36 libraries](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/CompactUpper.lean) supply all 244 entries. For the lower bound, select 36 of the 244 entries. The [selected entries and witnesses](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/CompactLower.lean) give a four-profile cover for every one of the $\binom{36}{2}=630$ pairs. For example, entry 0 supplies $234$, entry 2 supplies $453$, and the base supplies $512$ and $1040$. Together these four profiles cover all eleven rows. The counting argument gives the matching lower bound of 36.

The same number is exact for a larger class. Consider all rank-five requests that, up to mutual containment, have at most two distinct additions or use only masks from the alphabet. Mutual containment means $Y\preceq Z$ and $Z\preceq Y$. It allows deletion of duplicates, base-supplied masks, and additions contained in other retained masks.

* **Upper bound.** On the alphabet, extend to a maximal admissible subset. For requests with at most two distinct additions, the [two-mask test](https://github.com/jtraverso/relative-domination-products-ii/blob/db4c465bb869d56bfec6e8a9d4f598453899dd96/preprints/RELATIVE_DOMINATION/05_formalization/lean/Relative/CompactUpper.lean) checks all $2^{22}$ ordered pairs of subsets of the eleven rows, including repetitions. Every rank-five pair fits in one of the same 36 libraries. Repeating a mask covers the singleton case. Containment composes, so both arguments survive reduction.
* **Lower bound.** All 244 entries themselves belong to the class. The 36 selected requests therefore impose the same weight constraints on any cover of the class.

The optimum of 36 counts libraries under either integral or fractional coverage. Paper II's $39/8$ measures fractional reception on the base system, a different optimization.

## What changes when one row is added?

Keep $18=\{1,4\}$ and $69=\{0,2,6\}$ fixed. Change only the third profile.

| Third profile | Every pair preserves rank five | All three preserve rank five | Supplied by the displayed family of 36 |
|---|---|---|---|
| $552=\{3,5,9\}$ | Yes | Yes | No |
| $680=\{3,5,7,9\}$ | Yes | No | No |

For $552$, the rank test succeeds, yet none of these 36 libraries supplies the triple. The unrestricted theorem of Paper II still gives the product bound. Adding row 7 produces $680$. The three additions now leave only rows 8 and 10 uncovered, and the fixed exterior profile $1280$ supplies both. Thus $\{18,69,680,1280\}$ covers all eleven rows even though every pair of additions passes the rank test.

The two triples expose different limits. The first escapes this particular family of 36 libraries. The second shows why the pair criterion needs its alphabet hypothesis. The minimum over **all** rank-five extensions is outside the scope of this note.

[Reproduce the checks](VERIFICATION.md) · [Inspect the two triples in Lean](Note.lean)
