# Relative domination in Cartesian products at ranks four and five

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 27, 2026**

*Domination in Cartesian Products · Paper II*

Independent researcher, Santiago, Chile · [jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

[github.com/jtraverso/relative-domination-products-ii](https://github.com/jtraverso/relative-domination-products-ii) · [DOI 10.5281/zenodo.25701212](https://doi.org/10.5281/zenodo.25701212)

## Abstract

Suppose four closed neighborhoods are needed to cover nine specified vertices of a graph. How many centers are needed when those vertices are required in each of several columns of a Cartesian product? For any finite column set $R$ in the second factor $H$, at least $4\gamma_H(R)$ centers are necessary, even when centers outside the nine rows are available. The same bound holds if the nine vertices require more than four centers. For a fixed system of eleven rows, the corresponding bound with coefficient five holds under arbitrary additions of exterior profiles exactly when no four profiles cover the rows. On the unextended system the largest fair reception on the target rows has size four, and its fractional relaxation has value $39/8$. A projection that uses the real rows selected in neighboring columns attains five. Both product bounds admit a sharp correction for incomplete coverage.

**2020 MSC.** 05C69, 05C76. · **Keywords.** relative domination, Cartesian products, fair reception, fractional covering.

## 1. Dominating a rectangle

This is the second paper in the series *Domination in Cartesian Products*. Paper I [1] asked when one stock of placements pays for two demands, each with its own set of columns. For disjoint pairs, the answer requires the exclusion of a common center and balance of two signed graphs. Here a single demand prescribes a rectangle. Can the cost of covering its rows in one column be charged in full for each unit of the domination number of its columns?

A center outside the target rows can cover several of them in its own column. In an adjacent column it reaches none of them. This asymmetry is the main obstacle to counting the two costs together.

Let $G$ and $H$ be simple graphs. Think of $V(G)\times V(H)$ as a grid with rows indexed by $V(G)$ and columns by $V(H)$. For a finite set $U\subseteq V(G)$, write

$$
 \gamma_G(U)=\min\{|D|:D\subseteq V(G),\ D\text{ finite},\ U\subseteq N_G[D]\},
$$

where $N_G[D]$ is the union of the closed neighborhoods of the vertices in $D$. The centers in $D$ may lie anywhere in the graph. For finite sets $U\subseteq V(G)$ and $R\subseteq V(H)$, put

$$
 \Gamma(U,R)=\gamma_{G\mathbin{\square} H}(U\times R).
$$

A center $(v,h)$ serves $(x,c)$ horizontally when $h=c$ and $x\in N_G[v]$. It serves the cell vertically when $v=x$ and $h$ is adjacent to $c$. The cell of the center itself is counted horizontally.

**Theorem 1 (Nine target rows).** Suppose $U$ contains a set $X$ of nine vertices with $\gamma_G(X)\ge4$. Then for every finite $R\subseteq V(H)$,

$$
                         \Gamma(U,R)\ge4\gamma_H(R).
$$

Neither $G$ nor $H$ need be finite. The hypothesis concerns the cost of covering $X$ in $G$. Passing to the induced graph on $X$ would discard the exterior centers whose contribution is at issue. If $|U|\ge9$, any smaller witness of cost at least four can be enlarged to nine rows inside $U$, since adding rows cannot decrease the covering number. The theorem makes no assertion for $|U|<9$.

For finite graphs, write $\gamma(G)=\gamma_G(V(G))$. Vizing's conjecture [2] asks whether $\gamma(G\mathbin{\square} H)\ge\gamma(G)\gamma(H)$ always holds. See Brešar et al. [3] for a survey. Brešar [4] treated two factors of domination number three, and Sun [5] proved the bound when one factor has domination number three. Brešar [13] later gave another proof of the latter result. Hartnell and Rall [6] proved it when the domination number of a factor exceeds its $2$-packing number by one. The packing argument in Section 4 uses three rows with pairwise disjoint closed neighborhoods, allowing centers outside the target.

*Full targets.* If $\gamma(G)=4$ and nine vertices of $G$ require four centers, Theorem 1 with both targets full gives Vizing's inequality for $G$ and every finite $H$. The order of $G$ is unrestricted, but the nine-vertex witness is essential to this deduction. Han [11] covers all factors of domination number four through order eleven. Doublet [12, Theorems 1.1 and 1.3] extends this to order twelve and proves $\gamma(G\mathbin{\square} H)\ge16$ whenever both domination numbers are at least four. The relative statement here addresses the cost of prescribed subsets and does not settle Vizing's conjecture.

The formulation with unrestricted centers and partial targets also appears in Yu [9, Section 1.2]. Brešar and Rall [7] introduced fair reception. Colored cells and projection counts appear in Brešar et al. [8]. Wu and Peng [10] study column capacities and monotone palettes, and Han [11] studies fractional reception and certificates for domination number four. In the projection below, a column can change the color it gives up in response to its neighbors.

The second result fixes the incidence pattern on eleven rows and varies the available exterior centers. The one-column covering number again decides the product bound. This example also separates three ways of counting columns. The best integral and fractional receptions on the rows give four and $39/8$, respectively. The product coefficient is five. The difference comes into focus at a column that can give up either of two colors. The choice depends on which colors its neighbors already supply.

## 2. Profiles and the one-column test

Let $X$ be a finite set of rows. A *real* provider $i\in X$ has a profile $P_i\subseteq X$ containing $i$. An *exterior* provider $j\in Y$ has a profile $P_j\subseteq X$. The index sets are disjoint. A real provider placed at $v$ serves $P_i$ in column $v$ and its own row $i$ in adjacent columns. An exterior provider serves only its profile in column $v$. In a graph the profile of a vertex $u$ is $N_G[u]\cap X$.

A *stock* $S$ is a finite set of placements. Write $I_v$ and $J_v$ for its real and exterior selections in column $v$. For a selection $a=(I,J)$ put

$$
 P(a)=\bigcup_{i\in I\cup J}P_i,\qquad w(a)=|I|+|J|,\qquad e(a)=|J|.
$$

Write $a_v=(I_v,J_v)$. The stock is feasible for $R$ if

$$
X=P(a_v)\cup\bigcup_{u\sim v}I_u\qquad(v\in R).\tag{1}
$$

For $Z\subseteq X$, let $\operatorname{rk}(Z)$ be the minimum number of profiles covering $Z$. Say that the system has *coefficient* $p$ if every feasible stock for every $H,R$ satisfies

$$
|S|\ge p\gamma_H(R).\tag{2}
$$

It is enough to prove this for finite $H$. Restrict $H$ to the targets and the columns used by $S$. This preserves service and can only increase the minimum cost of dominating $R$. Taking a single target in a one-vertex graph shows that $\operatorname{rk}(X)\ge p$ is necessary.

**Theorem 2 (One-column tests).** The following statements hold.

1. On nine rows, suppose the real profiles are symmetric ($i\in P_j\iff j\in P_i$). The system has coefficient four if and only if $\operatorname{rk}(X)\ge4$, with arbitrary exterior providers.
2. On $X=\{0,\ldots,10\}$, encode a profile $P$ by $\sum_{i\in P}2^i$. Fix the following real and exterior profiles, in that order.

   $$
   \begin{aligned}
    &(15,39,7,25,24,98,96,384,384,512,1024),\\
    &(640,1280,1040,576,193,316).
   \end{aligned}\tag{3}
   $$

   For every extension by exterior profiles, coefficient five holds if and only if $\operatorname{rk}(X)=5$.

The base in (3) arose by keeping the common profiles in a family of eleven-row examples and asking which further exterior profiles could be admitted. Its real graph starts with a triangle on $0,1,2$. Attach the paths $0,3,4$ and $1,5,6$, then add the disjoint edge $78$ and two isolates $9,10$. In order, the six exterior traces are

$$
 \{7,9\},\quad\{8,10\},\quad\{4,10\},\quad\{6,9\},\quad
 \{0,6,7\},\quad\{2,3,4,5,8\}.
$$

Rows 7 and 8 have identical real profiles but different exterior neighbors. Their positions in the same column are interchangeable for horizontal coverage. In adjacent columns the two rows supply different cells.

![Real graphs on eleven and eight rows](figures/real_profiles.png)

**Figure 1.** Real adjacencies in the two systems. Panel (a) shows the base in (3). Panel (b) shows the final case of Lemma 7, with the isolated row $x$ omitted. Exterior profiles are specified separately.

Only the trace on $X$ matters for an exterior provider. Equal exterior traces can be identified, and an exterior copy of a real profile can be replaced by the corresponding real row. Merging repeated positions preserves service and cannot increase cost. Since $X$ is finite, even infinitely many indices give only finitely many distinct traces. In the second assertion the profiles $15,39,384,1040,576$ already cover $X$.

*Proof of Theorem 1 from Theorem 2.* Use the nine vertices of the witness as real rows and all remaining vertices of $G$ as exterior providers. Symmetry follows from adjacency in $G$. The rank is $\gamma_G(X)$ because the profiles include the traces of all centers. Every set dominating $U\times R$ satisfies (1) on $X$. Apply the first assertion. □

The graph interpretation of the second assertion also allows several vertices to carry the same label. Label the vertices of $G$ by providers. For each $x\in X$ require a vertex $u_x\in U$ labeled $x$ such that every vertex of $N_G[u_x]$ has a label whose profile contains $x$. Project each center to its label in the same column. Horizontal service at $u_x$ survives by hypothesis, and vertical service there projects to the real label $x$. Thus rank five in the indicated system gives $\Gamma(U,R)\ge5\gamma_H(R)$.

## 3. A projection using neighboring columns

Fix a positive integer $p$ and a coloring of the rows by a set $\mathcal{C}$ of $p$ colors. If each column $v$ displays at most $w(a_v)$ colors and every target sees all colors in its closed neighborhood, then (2) follows. Indeed, the columns displaying any one color dominate $R$. Summing their sizes counts at most $|S|$ displays.

The next criterion tests which colors a column can afford to lose. The eleven-row proof uses it directly. The nine-row proof also uses exchanges in which several columns share the cost.

### 3.1 Which columns and edges need to be tested?

For a selection $a=(I,J)$ and a set $M$ of rows supplied from outside the column, impose two tests.

1. Each $i\in I$ covers a row other than $i$ outside $M$ that no other selected provider covers.
2. For every nonempty $L\subseteq J$, the rows covered by $L$ and missed by both $M$ and the remaining selection cannot be covered by $|L|$ or fewer real profiles.

A *state* passes both tests for $M=\varnothing$ and has weight less than $p$. Two states $a,b$ are *compatible* if

$$
 w(a)+e(b)<p,\qquad w(b)+e(a)<p,
$$

each passes both tests with the other's real selection as $M$, and at least one real selection contains a row missed horizontally at the other state.

**Lemma 3 (Normalization).** If (2) fails, there is a finite counterexample whose target columns are states and whose adjacent target columns are compatible. Moreover, at every column $v$, including nontargets,

$$
w(a_v)+\sum_{u\sim v} e(a_u)<p .\tag{4}
$$

*Proof.* Minimize successively the total cost, the number of exterior placements, the number of real placements in target columns, and the number of edges between targets. The right graph and its targets may vary.

Fix $v$. Remove the targets in $N_H[v]$, the real placements at $v$, and all exterior placements in $N_H[v]$. The remaining stock is feasible for the remaining targets. Adding $v$ to any set dominating those targets suffices for the original ones. If the deletion saved at least $p$ placements, it would give a smaller counterexample. The number deleted is exactly the left side of (4).

At a target $v$ take $M=\bigcup_{u\sim v}I_u$. If the first test fails at $i$, move that placement to a new nontarget vertex adjacent precisely to the old vertices in $N_H[v]$. The new placement supplies row $i$ at every target where it was needed. The new vertex can be replaced by $v$ in any dominating set for $R$, so this move preserves the domination number and improves the third minimum. If the second test fails, replace the indicated exterior placements by the real ones. This improves the first or second minimum. The tests continue to hold when $M$ shrinks.

Finally, if neither real selection on a target edge supplies a row missed at the opposite end, deleting the edge preserves feasibility. The domination number cannot decrease. This contradicts the last minimum. □

### 3.2 The colors a receiver must protect

For a set of rows $Z$, write $\chi(Z)$ for the set of its colors. Define

$$
 O_a=\chi(I),\qquad M_a=\chi(X\setminus P(a)),\qquad
 F_a=\mathcal{C}\setminus(O_a\cup M_a).
$$

The colors in $O_a$ are occupied. Each color in $M_a$ must occur in a neighboring real selection. A color in $F_a$ is unoccupied but all its rows are covered horizontally. Call $a$ *exceptional* if $|O_a|+|F_a|>w(a)$.

Suppose that for each exceptional state $a$ and each $N$ with

$$
                    M_a\subseteq N\subseteq M_a\cup O_a
$$

a color $s(a,N)\in O_a\cap N$ has been chosen. This requires $O_a\cap M_a\ne\varnothing$ for every exceptional state, as is seen by taking $N=M_a$. At a receiving state $b$, consider any $t\subseteq F_b$ with $|O_b|+|t|\le w(b)$. Choose a palette $Q=Q(b,t)$ containing $O_b\cup t$ with $|Q|\le w(b)$.

For $c\notin Q$, let $\mathcal{P}_c$ consist of the exceptional states $a$ compatible with $b$ that satisfy

$$
\begin{aligned}
 &F_a\cap Q=\varnothing,\qquad O_a\cap t=\varnothing,\\
 &M_a\cup O_b\subseteq N\subseteq M_a\cup O_a
       \quad\text{and}\quad s(a,N)=c\quad\text{for some }N.
\end{aligned}\tag{5}
$$

These states could supply $c$ and then give it up. Write $I_a$ for the real selection of $a$ and $X_c$ for the rows of color $c$.

**Theorem 4 (Projection criterion).** Suppose the choices above can be made with the following properties.

1. Every exceptional state satisfies $O_a\cap M_a\ne\varnothing$ and $|O_a|+|F_a|=w(a)+1$.
2. If compatible exceptional states satisfy $O_a\cap F_b=O_b\cap F_a=\varnothing$, then $|F_a\cap F_b|\ge2$.
3. For every receiver, every eligible $t$, and every $c\notin Q$, either $\mathcal{P}_c$ is empty or

   $$
   X_c\setminus P(b)\not\subseteq \bigcup_{a\in\mathcal{P}_c} I_a .\tag{6}
   $$

Then the system has coefficient $p$.

*Proof.* In a counterexample as in Lemma 3, let $N_v$ be the occupied colors in the open neighborhood of $v$ and put $U_v=\mathcal{C}\setminus(O_{a_v}\cup N_v)$. At a target, $M_{a_v}\subseteq N_v$ by feasibility, so $U_v\subseteq F_{a_v}$. A target is deficient if $|O_{a_v}|+|U_v|>w(a_v)$. At such a vertex the state is exceptional and $U_v=F_{a_v}$ by the first condition. Hence $N_v$ is disjoint from $F_{a_v}$, so $M_{a_v}\subseteq N_v\subseteq M_{a_v}\cup O_{a_v}$. This makes $N_v$ an allowed argument of $s$.

At each nondeficient target use $Q(a_v,U_v)$. At nontargets retain the occupied colors. Each deficient target will omit one color from $O_{a_v}\cup U_v$.

First consider deficient targets with a deficient neighbor. Adjacent deficient targets satisfy the second condition because an occupied color at one end cannot be unseen at the other. They can choose omissions in $U_v$ so that a neighbor retains the omitted color. To see this, take a largest subset with such choices and witnesses inside the subset. For an unassigned vertex, take a deficient neighbor. If that neighbor is assigned, omit a common unseen color different from its omission. If both are unassigned, give them two distinct common unseen colors to omit. Either extension contradicts maximality.

At a deficient target with no deficient neighbor, omit a color of $U_v$ displayed by a neighbor if possible. Otherwise omit $s(a_v,N_v)$. The latter color is occupied at a neighbor, which retains it. These rules ensure that each deficient target sees all colors. In particular, a deficient target that drops an occupied color has no deficient neighbor.

Now suppose a nondeficient target $v$ fails to see $c$. Since $c$ belonged neither to its occupied colors nor to $U_v$, some neighbor originally occupied $c$. A nontarget retains all its occupied colors, as does a nondeficient target. Every neighbor originally occupying $c$ is therefore a deficient target compatible with $v$ by Lemma 3. It gave up $c$ by the last rule. Its free colors avoid $Q(a_v,U_v)$, for otherwise it would have omitted a free color. The other conditions in (5) follow from adjacency. Hence the pool is nonempty. A row witnessing (6) needs vertical service by (1). Its supplier occupies $c$ but cannot belong to the pool, a contradiction. Counting displays completes the proof. □

## 4. Reducing the nine-row problem

The proof of the first assertion of Theorem 2 is computer-assisted. Its finite part concerns the left side alone. In particular, the proof never places a bound on the number of columns. The plan is to enlarge the available profiles until the covering rank is exactly four, then use the number of real isolates to select a certificate. Each certificate either constructs a projection for all right factors or reduces the remaining real incidences to a smaller list. Section 5 follows the last matrix through the argument.

### 4.1 Saturation and packing

Keep the real profiles $P_i$ and let $\mathcal{L}$ be the family of distinct available traces, including all real profiles. Call the resulting pair a *frame*. A frame is valid if the real incidence is reflexive and symmetric and $\operatorname{rk}(X)\ge4$. Enlarge the real profiles and the family $\mathcal{L}$ simultaneously under inclusion to obtain a maximal valid frame, called saturated. There are only finitely many choices. Any stock feasible before enlargement remains feasible afterward, with the original real labels. An enlarged system may use exterior copies of all traces in $\mathcal{L}$.

In a saturated frame,

$$
s\in\mathcal{L}\quad\Longleftrightarrow\quad
                         \operatorname{rk}(X\setminus s)\ge3 .\tag{7}
$$

Indeed, if $s$ is present, two further traces cannot complete a cover. If $s$ is absent, adjoining it makes a cover of size at most three possible. That cover must use $s$. In particular, $\mathcal{L}$ is closed under taking subsets. A missing real edge $ij$ is impossible if $P_i\cup\{j\}$ and $P_j\cup\{i\}$ both belong to $\mathcal{L}$, since it could be inserted while keeping $\mathcal{L}$ fixed.

**Lemma 5 (Three separated rows).** If a valid frame has three rows such that every trace meets at most one of them, it has coefficient four.

*Proof.* Call the three rows anchors. Initially display at each column the anchors covered horizontally. Each placement accounts for at most one of them. Give a fourth color to every column with a spare slot. Among the targets that still cannot see this color choose a maximal independent set $I$.

At $v\in I$, adjoin temporarily the real profiles of the anchors not reached horizontally. The resulting list has at most three profiles, so it misses a row $y$. Some neighbor $u$ selects real row $y$. Since $u$ has no spare slot, $P_y$ meets an anchor $i$. By symmetry $y\in P_i$. Therefore $i$ was reached at $v$, since otherwise $P_i$ was adjoined. Also $v$ did not select $i$ itself.

At $v$ replace the display of $i$ by the fourth color. The neighbor $u$ keeps $i$ by independence. A target missing $i$ horizontally still has a neighbor selecting real row $i$, and this display was never exchanged. Thus all anchor colors remain visible. Maximality of $I$ gives visibility of the fourth color. □

Saturation also explains why a theorem for rank exactly four can handle higher ranks. Choose an inclusion-maximal trace $s$ and a row $y$ outside it. The trace $s\cup\{y\}$ is absent, so two traces cover its complement. Together with $s$ and $P_y$ they give a cover of size at most four. Thus a saturated frame has rank exactly four.

To realize it in a graph, start with the prescribed real incidences. Add one exterior vertex for each trace $s\in\mathcal{L}$ and join it to the rows in $s$. The target set $X$ then has relative domination number four. Each placement in the frame gives a graph placement with the same service on the targets. This is the passage between the graph and frame statements used in the finite reduction.

A real isolate is a row $x$ with $P_x=\{x\}$. Two real isolates cannot share a trace in a saturated frame, by the missing-edge test. Lemma 5 therefore handles three or more isolates. Without three separated rows, every trace on nine rows has size at most five. Otherwise its complement has at most three rows and rank at least three by (7). It must consist of three separated rows.

### 4.2 Private rows and the single isolate

On the nonisolated rows choose a minimum cover by real profiles. Among such covers choose one whose set $D$ of centers has as many members as possible adjacent to another member. Each center $i$ has a private row outside $D$, that is, a row reached by $i$ and by no other center in $D$. Indeed, if $i$ has none, minimality implies that $i$ has no neighbor in $D$. Replace it by any neighbor outside $D$. That neighbor was already reached by a retained center, and it covers $i$. No previous adjacency among retained centers has been lost, a contradiction.

Write $a$ for the number of isolates, $d=|D|$, and $b$ for the number of rows left after setting aside the isolates, centers, and one private row per center. The private rows are distinct. Thus $a+d\ge4$ and $a+2d+b=9$. For $a\le2$ the possibilities for $(d,b)$ are

$$
 \begin{array}{c|ccc}
 a & 0 & 1 & 2\\ \hline
 (d,b)&(4,1)&(3,2),\ (4,0)&(2,3),\ (3,1).
 \end{array}
$$

If $x$ is the only isolate, split the other eight rows into a set $K$ and a remaining set $T$, called the tail. Put

$$
 K=\{y\ne x:\{x,y\}\in\mathcal{L}\},\qquad T=X\setminus(K\cup\{x\}).
$$

No trace through $x$ meets $T$. Each pair in $T$ has a common supplier, since otherwise it forms a separated triple with $x$.

**Lemma 6 (Complementary traces).** In a saturated frame, for $x\notin s$,

$$
                s\cup K\in\mathcal{L}\quad\Longleftrightarrow\quad
                          T\setminus s\notin\mathcal{L} .
$$

*Proof.* If both traces were available, adjoining $\{x\}$ would give a cover of size at most three. If $s\cup K$ is absent, two traces cover its complement by (7). One covers $x$, so the other covers $T\setminus s$. Use downward closure. □

### 4.3 Three ways to finish a frame

Call a set *supported* if one trace contains it. The following reductions state what the finite tests can use without knowing the complete list of exterior traces. The arguments for Auxiliary Lemmas A–C outline the reductions. The accompanying Lean proofs verify the local exchanges and the remaining finite cases.

**Auxiliary Lemma A (A closed region).** In a saturated frame with an isolate $x$, suppose some nonempty supported set $Z$ outside $x$ has no real edge leaving it. Then the system has coefficient four.

*Reduction to the two-block exchange.* The sets $\{x\}$ and $Z$ are disjoint supported regions. Each induces a clique, since a missing edge inside a region could be inserted by downward closure and saturation. Moreover, each region is itself a trace. The union of the two regions cannot be a trace, since each real profile in either region could then be extended across the cut. Thus two traces cover the remaining rows by (7). The two-block exchange treats each region as one color. When this color is needed and no row of the region is selected, only exterior placements can cover the region horizontally. Completing the other colors with one supplier apiece bounds this charge by the number of exterior placements. The exchange for the remaining two colors is the one used for two isolates below. Treating the two regions together ensures that a trace meeting both is charged only within the joint budget. □

**Auxiliary Lemma B (Four supported classes).** In a valid frame partition the rows into four supported classes. Suppose each class induces a clique or has a row with no real neighbor outside the class. For every set $I$ of fewer than four nonisolated real rows, count once each class that meets $I$ or is contained in $\bigcup_{i\in I}P_i$. If the count is at most $|I|$ for every such $I$, the system has coefficient four.

*Projection argument.* In a normalized counterexample charge a column for the classes it occupies or covers horizontally. The test rules out an excess with real placements alone at a target. A column with exterior placements alone can pay by completing a cover with one supplier per remaining class. For a mixed column over budget retain only colors represented by a selected real row whose profile stays inside its class or covers it. To count these colors, replace each profile of the first kind by a supplier of its class. No covered row is lost. The rank test now pays for the retained colors together with the horizontally complete classes.

The local verification uses the internal row or the clique to check the requests that still need a display. Its only joint charge arises when an overbudget column has a neighbor with an exterior placement. In that case it has weight two, keeps no color, and has just one such neighbor. Group the columns at that neighbor. Four slots pay for all colors. In a group of cost three, requesting all four would force the three placements to cover all rows horizontally between them. A missing row would require another donor that dropped its color, contrary to the uniqueness condition. The grouping argument is given explicitly in Section 5.3. The local checks cover both types of class. □

**Auxiliary Lemma C (One isolate).** Suppose a saturated nine-row frame has a unique isolate $x$ and no three separated rows. Each of the following conditions suffices for coefficient four.

1. The tail $T$ requires at least three traces.
2. The tail has at most two rows.
3. The other eight rows induce a cycle.

*Computer-assisted proof.* In the first case reserve the placements reaching $x$ horizontally. Their columns dominate $R$, since vertical service to $x$ comes from a real placement at $x$. None of these placements can supply $T$. The three-color proof on the remaining rows gives the other $3\gamma_H(R)$ placements. For tails of up to six rows it uses pairings and projections. The seven- and eight-row tests in Table 1 below check the remaining cases. In particular, on eight rows a terminal case requires exchanging a color with a neighboring column.

For the second case the positions outside $T$ can share a trace with $x$. If two real profiles cover seven of the eight rows, the remaining row must lie in $T$, or a third trace finishes the cover. This restricts the possible positions of a tail of size one or two. For the empty tail the tests either give a projection or leave an eight-cycle. For the third case, number the cycle in the order $0,1,3,5,7,6,4,2$. If $K$ is empty, the rank-three argument applies. Otherwise the cycle certificate uses a row in $K$ and reflects the labeling to make the required exchange. These checks hold for every admissible exterior family. □

### 4.4 The finite reduction

The following lemma specifies the input and output of the finite part of the proof. Row masks use the convention of (3). In particular the first bit is the coefficient of $2^0$.

**Lemma 7 (Reduction to one matrix).** To prove the first assertion of Theorem 2, it suffices to establish coefficient four for saturated frames on nine rows with an isolate $x$, at least two members of $K$, and a supplier for each pair in $T$, in which the other eight real rows can be ordered with masks

$$
(31,99,101,105,145,46,78,144).\tag{8}
$$

The bits refer only to the eight ordered rows. Equivalently, join 0 to $1,2,3,4$, take all six edges between $\{1,2,3\}$ and $\{5,6\}$, and add $47$. There are no other edges. See Figure 1(b).

*Computer-assisted proof.* First restrict to saturated frames as above. The finite proofs use two kinds of data. A binary tree describes the remaining symmetric real matrices. A certificate at a terminal matrix proves a projection inequality or gives an incidence condition that any remaining exterior family must satisfy. The latter conditions are implications quantified over the family $\mathcal{L}$. An exterior family is never inferred from the real matrix alone.

Table 1 gives the sizes of the binary trees used along this route. A leaf represents a terminal inference, which may settle many matrices at once. The counts are for separate tests and are not counts of inequivalent graphs.

**Table 1. Binary certificates for the nine-row reduction**

| Test | Leaves |
|---|---:|
| No real isolates | 1,808 |
| Tail of rank at least three, seven rows | 617 |
| Tail of rank at least three, eight rows | 7,844 |
| Empty tail | 1,275 |
| One tail row | 6,812 |
| Two tail rows | 8,127 |
| Remaining ranks one and two | 10,995 |

*No isolates.* Order the four centers first, their private rows next, and the last row separately. The center-to-private-row submatrix is the identity. The tree starts with these entries and the diagonal fixed. It eliminates three-trace covers, oversized real traces, and equivalent labelings, and tests the remaining layouts for a cover by four supported classes. In the principal test three classes are cliques. A real selection in a clique covers the class horizontally. If a target sees no real selection from that class next door, feasibility again forces horizontal coverage of the class. Charging all such classes is legitimate, since adjoining one supplier per incomplete class completes a cover. The fourth class uses the remaining slots and exchanges with neighbors. The exchange is needed only at a column that selects a central row but lacks a slot for its color. A noncentral display not occupied there can be traded for the central color if a neighbor keeps the display. First use neighbors that need no exchange. In the remaining deficient set take a maximal independent set. Its members keep their initial displays, and every other deficient column has a stationary neighbor. The certificate checks that the required trades exist and that a target still needing the central color has a donor that keeps or recovers it. Three cliques alone would not justify the trade.

*Two isolates.* The other seven rows can be covered by two traces. Indeed, the pair of isolates is absent, so (7) applies. Split the seven rows into two supported classes so that no real row covers the entire opposite class. To obtain such a split, minimize the number of nonadjacent pairs within classes. A row covering the opposite class can move there and supply it. It must leave behind a nonneighbor, since a single trace cannot cover all seven rows. The move would improve the minimum.

The exchange uses two donors that can give up the same isolate color. When a receiver misses a whole class horizontally, every row of the class needs a real donor. If the available isolate colors of these donors are pairwise disjoint, the unresolved case has two rows and two donors with opposite isolate colors. Each donor uses an exterior trace for its isolate. Each row of the other class misses at least one of the two donated rows by the choice of split. By symmetry it must be covered by the corresponding exterior trace in the exchange configuration. These two traces and a supplier of the first class would cover the nine rows. The verified exchange also handles partial horizontal coverage and coordinates the choices at different receivers.

*One isolate.* Apply Auxiliary Lemmas A–C. In the remaining frames every nonempty supported set outside $x$ has a real edge leaving it. The size and rank tests leave the following possibilities.

$$
 \begin{array}{c|l}
 \operatorname{rk}(T)& |K|\\ \hline
 2&2,\ 3,\ 4,\ 5\\
 1&4,\ 5 .
 \end{array}
$$

For these cases use one tree on eight rows. Each node has lower and upper Boolean matrices $L_-,L_+$ bounding the unknown incidence matrix entrywise. The root has the identity and the all-ones matrix. Splitting an entry $ij$ sets both symmetric entries to zero in the upper matrix on one branch and to one in the lower matrix on the other. Choose a labeling maximizing a fixed binary score. A permutation whose score on $L_-$ exceeds the score of $L_+$ rules out the entire node.

Other terminal checks use only implications valid throughout the node. For example, two rows of $L_-$ covering all eight active rows would give a three-trace cover with $\{x\}$. A row with six forced entries violates the trace bound. If $L_+$ forbids an edge but both enlarged profiles are forced to be available, saturation excludes the node. A closed neighborhood with no real edge leaving it is handled by Auxiliary Lemma A. Other terminal tests recognize a verified coloring, the cycle, or an exact catalog matrix. Induction on the two children of every split proves that these tests cover the root. In particular an exact match is accepted only when the bounds fix the matrix.

*The catalog.* At an exact leaf the eight row masks are compared with an indexed list of 177 matrices. The comparison fixes the real graph only. The obligation at an index is to prove the product bound for every saturated frame realizing that matrix under the remaining hypotheses. The checked partition consists of 48 exclusions, 128 indices with a proved bound, and index 80. In the exclusions, a typical test forces a row $i$ into $T$ when two profiles cover the other seven active rows. A supplier of $\{x,i\}$ would complete a three-trace cover. The positive certificates combine class colorings, protected rows, and splits of complements as in Lemma 6. The three index sets are disjoint and exhaust the list. Index 80 has precisely the rows in (8). This gives the stated reduction. □

## 5. The last eight-row matrix

Number the rows in (8) from 0 to 7 and retain $x$ for the isolate. Write $[Z]$ if a trace contains $Z$. Panel (b) of Figure 1 displays the three common neighbors of 5 and 6. The last case illustrates how saturation can determine a useful supplier without determining all exterior traces.

### 5.1 Forcing a supplier

Assume that the bound fails. The profiles of 0 and 1 together miss only $7$ and $x$, so $[\{7,x\}]$ is impossible. The profiles of 6 and 4 together exclude $[\{5,x\}]$ in the same way, and those of 5 and 4 exclude $[\{6,x\}]$.

Three coloring tests exclude additional suppliers. The table gives the classes used in each test.

$$
\begin{array}{c|c}
 \text{Supplier assumed}&\text{Classes, with braces suppressed}\\ \hline
 \{0,1,4,7\}&25,\ 36,\ 0147,\ x\\
 \{3,x\}&15,\ 26,\ 047,\ 3x\\
 \{2,x\}&16,\ 35,\ 047,\ 2x
\end{array}
$$

Here $25$ denotes $\{2,5\}$, for example. The first test uses two real pairs and the proposed trace. The last two use the real trace of 4 for $\{0,4,7\}$ and put $x$ in the fourth class. In each case the verified implication is that failure of the four-color bound with these suppliers forces a trace containing $4,7,x$. The profiles of 0 and 1 rule out that trace.

Since $\{0,1,4,7\}$ is absent, two traces cover $\{x,2,3,5,6\}$ by (7). The one through $x$ misses all four other rows by the exclusions just proved and downward closure. Consequently

$$
                         [\{2,3,5,6\}].
$$

Together with the profile of 4, this excludes $[\{1,x\}]$. Since $|K|\ge2$ and rows $1,2,3,5,6,7$ are excluded, both 0 and 4 belong to $K$. In particular, $[\{0,x\}]$ holds.

### 5.2 Two protected rows

Use the classes

$$
 A=\{0,1\},\qquad B=\{4,7\},\qquad C=\{2,3,5,6\},\qquad D=\{x\}.
$$

Each class has a supplier. The first two are cliques. The protected rows of $C$ are 2 and 3. The exclusions above show that a trace through $x$ misses each protected row. Nor can a trace contain $1,4,7$, since suppliers of $C$ and $\{0,x\}$ are available.

Here is the final projection check. For a set of at most two real selections away from $x$, count the classes occupied or fully covered by the selections. If the count exceeds the number of selections, the set consists of one row of $B$ and one of $C$, avoids both protected rows, and misses a row of $C$. The test uses only the eight displayed real profiles.

In a minimum counterexample mark the targets with no exterior placement that have this two-row pattern and no neighboring real selection in $A$. Choose a maximal independent set of marked targets. A chosen column keeps $A,B$. Every other marked column now sees $A$ next door. Start all other columns with the colors of their real selections. At a column with exterior placements erase $C$ if there are at least two such placements, or if the column has no chosen neighbor, no neighboring real selection in $A$, and no protected row of its own selected.

### 5.3 Paying for the displays

Write $\Phi_v$ for the colors retained by column $v$. Let $W_v$ be empty at nontargets and put $W_v=\mathcal{C}\setminus\bigcup_{u\sim v}\Phi_u$ at targets. A column can finish on its own whenever $|\Phi_v\cup W_v|\le w(a_v)$. The next observation explains precisely what the local checks must establish when this fails.

**Auxiliary Lemma D (Grouping columns).** Join each designated column to its unique neighbor with exterior service. Suppose both endpoints have exterior placements, every designated column costs at least two and retains nothing, and every column outside these links can finish on its own. If a link forms a group of total cost three, suppose both endpoints retain nothing and their requests together have size at most three. Then all displays can be paid for, provided every column can pay for its retained colors.

*Proof.* If two designated columns point to each other, keep just one direction, using a fixed order. Any other arrow ends at a column with no outgoing arrow, since a designated endpoint has just one neighbor with exterior service. Thus each group has a center adjacent to every other member. For a total cost of at least four, display all colors at the center. For cost three, display the union of the two request sets there. Every member now sees its requests. Within linked groups, only centers can have retained colors, and they still display those colors. No request in another group is affected. Finally sum over the disjoint groups and single columns. □

In the present matrix designate each column of weight two with exterior placements and no retained color that has a neighbor with exterior service. Uniqueness follows from (4). The local checks for Auxiliary Lemma D separate three situations.

*Real placements only.* A chosen target retains $A,B$. It cannot request $D$ because $x$ must be supplied vertically. To request $C$, a missed row of $C$ would have to come from a neighbor dropping that color. A neighbor with two exterior placements is excluded by (4), and a chosen neighbor is excluded by independence. A neighbor with one exterior placement sees the chosen target, so it keeps $C$ if it selects that color. For an unchosen target the local count uses the two-row test above. In particular, a selected row of $A$ misses two rows of $C$. If both must come from donors with at least two exterior placements, (4) permits only one such donor and leaves it at most one real placement. When only $B$ is selected, the protected rows 2 and 3 play the same role.

*Exterior service without a link.* The useful witnesses are rows 1 and 7. A trace through $x$ misses both. A real row reaching 7 belongs to $B$ and misses 1. Neither protected row reaches either witness. If no protected row is selected and no chosen target is adjacent, retaining $C$ at a mixed column requires an incoming $A$, so a charge for $A$ there requires an actual selection of that color. The remaining local check uses the exclusion of a single trace containing $1,4,7$. Together these tests give $|\Phi_v\cup W_v|\le w(a_v)$.

*A group of cost three.* Write $v$ for its designated member and $u$ for its neighbor. The latter has just one exterior placement. If $v$ sees a chosen column, it can request only $C,D$. If the two columns together requested all four colors, $u$ would have to request both $A$ and $B$. Each would then be horizontally complete at $u$, impossible with one trace. Otherwise the requested classes at $v$ are covered horizontally there. If $u$ sees a chosen column, it cannot request both $C,D$, since that would require its trace to contain $x,2,3$. If neither sees a chosen column, any requested row not covered at $u$ must be supplied by the unique designated neighbor $v$. Four requested colors between them would then give a cover by three profiles. Thus at most three colors are requested.

The local checks include the possible positions of the chosen columns. Auxiliary Lemma D gives coefficient four for (8), completing the computer-assisted proof of Theorem 2(1).

## 6. Eleven rows and arbitrary exterior profiles

For the second assertion of Theorem 2, assume that no four profiles cover all eleven rows. Use the following five color classes throughout.

$$
 A=\{0,1,2\},\quad B=\{3,4\},\quad C=\{5,6\},\quad
 D=\{7,9\},\quad E=\{8,10\}.
$$

The real profiles of 7 and 8 coincide. Their vertical contributions differ. Selecting 7 transmits row 7 in color $D$, while selecting 8 transmits row 8 in color $E$. The following proof uses this distinction twice.

### 6.1 A finite test independent of the library

Write $r$ for the selected real rows and $z$ for the union of the $e$ selected exterior profiles. At a target in Lemma 3, neither 9 nor 10 can be selected, since each covers only itself. The information needed for the next calculation consists of $e$, nine membership bits for $r$, and eleven for $z$. For fixed $e$ the number of bits is independent of the number of providers.

Let $\operatorname{rk}_0$ use only the profiles in (3). Every state satisfies

$$
|r|+e\le4,\qquad \operatorname{rk}_0(X\setminus z)\ge5-e,\qquad
                    e=0\ \Longrightarrow\ z=\varnothing .\tag{9}
$$

Indeed, any smaller cover of the complement would complete a cover by at most four profiles. The test need not decide whether a particular library realizes $z$.

**Lemma 8 (Exceptional selections).** Each exceptional state has excess one, $w\ge3$, and $e\ge1$. Either $7\in r$, $D\in M$, and $E\in F$, or $8\in r$, $E\in M$, and $D\in F$. At $w=3$ and $e=1$ the following list is exhaustive.

$$
\begin{array}{c|c|c|c}
 r & \text{Additional free color} & \text{Usual omission}
     & \text{Omission if }A\in N\\ \hline
 \{7,0\}&B&D&A\\
 \{8,1\}&C&E&A\\
 \{8,0\}&B&E&E\\
 \{8,5\}&A&E&E
\end{array}
$$

The last two columns specify the choice of $s$ in Theorem 4.

*Proof.* For each $0\le e\le4$, run through subsets $r$ of $\{0,\ldots,8\}$ and subsets $z$ of $X$. Discard words failing (9). Form

$$
 P=z\cup\bigcup_{i\in r}P_i,\qquad O=\chi(r),\qquad
 M=\chi(X\setminus P),\qquad F=\mathcal{C}\setminus(O\cup M).
$$

Discard $|O|+|F|\le |r|+e$. On the remaining words the tests for excess at least two or failure of one of the listed conditions all return false.

For precision, the verification evaluates the predicates in parallel, one bit per word. To exclude a nonempty exterior selection it uses a list of base covers of length less than $5-e$, testing whether any covers $X\setminus z$. Completeness of this list is unnecessary. Each listed cover is checked to use only base profiles, so any additional words retained by this procedure merely strengthen the check. The passage from an actual state to its word is verified separately for all libraries. □

For every exceptional state, including those with $w=4$, the default is to omit $D$ when 7 is selected and $E$ when 8 is selected. Each is occupied and belongs to $M$, hence to $N$. The rule switches to $A$ only when $A\in N$ and the state occurs in one of the first two lines of the table for $w=3$, $e=1$. This is legal because the selected row 0 or 1 has color $A$.

Consider compatible exceptional states whose occupied colors avoid the other's free set. The inequalities $w(a)+e(b),w(b)+e(a)<5$ put both states in the table. They have the same free color among $D,E$. Also, $A$ is occupied at both ends or free at both. If occupied at both, each real selection lies in $\{0,1,7,8\}$ and each horizontal cover contains all four rows. This violates compatibility. Thus both have $A$ free, proving the second condition of Theorem 4.

### 6.2 Why only small receivers matter

At a receiver $b$ extend $O_b\cup t$ to a palette $Q$ of size $w(b)$. Suppose $a\in\mathcal{P}_c$ for $c\notin Q$. The set $F_a$ avoids $Q\cup\{c\}$, and Lemma 8 gives

$$
 |F_a|=w(a)+1-|O_a|\ge e(a)+1 .
$$

Consequently $|Q|+e(a)<4$. Also $w(a)+e(b)<5$. Since $e(a)\ge1$ and $w(a)\ge3$, a nonempty pool requires

$$
                           w(b)\le2,\qquad e(b)\le1.
$$

Only $A,D,E$ can be omitted. When $e(b)=0$, use the witness rows $2,9,10$ for these colors, respectively. Without the color in $Q$, the corresponding row cannot be covered horizontally. A donor dropping $A$ selects 0 or 1 and never 2. No donor selects 9 or 10. This proves (6) in this case.

### 6.3 One exterior placement

It remains to choose $Q$ when $e(b)=1$ and $w(b)\le2$. There is at most one selected real row, and $|t|\le1$. Write $P=P(b)$ and introduce two conditions

$$
 d:\ B\in Q\ \text{or}\ E\in Q\ \text{or}\ D\in t,\qquad
 f:\ C\in Q\ \text{or}\ D\in Q\ \text{or}\ E\in t .
$$

By (5), $d$ excludes the switch from $D$ to $A$ in the first line of the table. Similarly $f$ excludes the switch from $E$ to $A$ in the second line.

Choose $Q$ of the prescribed size subject to the following requirements.

1. If $A\notin Q$, at least one of the following conditions holds.

   $$
    2\notin P,\quad d\land f,\quad d\land(0\notin P),\quad f\land(1\notin P).
   $$
2. If $D,E\notin Q$ and $|Q|=2$, require $A\in Q$ only when $A\in O_b\cup t$.
3. If $D,E\notin Q$ and $P$ meets $\{9,10\}$, require $|Q|=2$. If also $10\in P$, require both

   $$
                 B\in Q\ \text{or}\ A\in t,\qquad
                 A\in Q\ \text{or}\ C\in t .
   $$

Here is the finite existence check. When $e(b)=1$ and $w(b)\le2$, the single exterior profile $z$ satisfies $\operatorname{rk}_0(X\setminus z)\ge4$ by (9). Every profile passing this rank test is contained in one of the following masks.

$$
\begin{gathered}
15,\ 46,\ 206,\ 234,\ 237,\ 286,\ 311,\ 315,\ 316,\ 469,\\
470,\ 549,\ 553,\ 556,\ 680,\ 853,\ 1044,\ 1068,\ 1320 .
\end{gathered}
$$

For each upper mask, use either no real row or one of 0 through 8. Take $t$ empty or a singleton disjoint from the occupied colors whose class is horizontally covered. Try each of the five colors as a single insertion into $O_b\cup t$, allowing a repeated color. This finite test verifies the list and supplies a valid choice in each case. Shrinking the upper mask to the actual mask preserves the requirements. Every $t$ eligible for the smaller mask was eligible for the larger one.

To check (6) for $A$, the first requirement gives either row 2 as a witness, no possible switch, or a row missed by the only possible type of switching donor. For example, if $d$ holds and row 0 is missing, only a selection of $\{8,1\}$ can drop $A$, and it cannot supply 0.

Suppose now a donor drops $D$ or $E$ outside $Q$. Both colors must be outside $Q$, because the other one is free at the donor. If the corresponding witness 9 or 10 is missing horizontally, it proves (6). Otherwise $|Q|=2$, forcing $e(a)=1$ and $w(a)=3$. In the first two lines of the table, $Q$ avoids $D,E$ and the additional free color $B$ or $C$. With two slots it must therefore be $\{A,C\}$ or $\{A,B\}$, respectively. The donor occupies $A$, so $A\notin t$. By the second requirement $A\in O_b$, triggering the switch. Neither line can drop $D$ or $E$.

The last two lines can drop only $E$. With $10\in P$, the third line is excluded because $B$ is free and $A$ occupied at the donor. The fourth is excluded because $A$ is free and $C$ occupied. These are exactly the two clauses of the third requirement. This proves the receiver test. Theorem 4 now proves Theorem 2(2).

## 7. What a fixed choice of test sets can certify

Return to the base in (3). Number its providers from 0 through 16, with 0 through 10 real. A selection $S$ *receives* a nonempty set $Z\subseteq X$ if it selects a real row in $Z$ or covers $Z$ horizontally. In the terminology of Brešar and Rall [7], restrict the blocks of a fair reception to the target rows. The resulting integral problem asks for as many disjoint nonempty blocks as possible subject to each $S$ receiving at most $|S|$ blocks.

For the fractional version, adapt the approach of Han [11] to the target rows. Assign nonnegative rational weights to the nonempty subsets of $X$. The program on these targets is

$$
\max\sum_Z q_Z,\qquad
 \sum_{Z\text{ received by }S}q_Z\le |S|\quad
             \text{for every selection }S .\tag{10}
$$

Weights may be encoded as repeated sets with a common positive denominator. Test sets in (10) contain only target rows. Selections may use every provider.

**Theorem 9 (Reception on the eleven rows).** On the base in (3), the integral optimum is four, the optimum of (10) is $39/8$, and the sharp product coefficient is five. The upper bound $39/8$ persists under arbitrary additions of exterior profiles.

*Proof.* The four disjoint blocks

$$
            \{0\},\qquad \{4,5\},\qquad \{7,8,10\},\qquad \{9\}
$$

have masks $1,48,1408,512$ and form a fair reception. It suffices to check selections of size at most three. For the fractional lower bound assign $1/8$ to each occurrence in the following list, adding the weights of equal entries.

$$
\begin{gathered}
 7,7,7,9,9,24,34,44,50,69,80,96,96,104,129,136,192,224,278,278,\\
 290,388,400,448,512,512,512,512,536,640,768,\\
 1024,1024,1024,1024,1024,1024,1304,1536 .
\end{gathered}
$$

For $|S|\le4$, count the entries meeting the selected real rows or contained in the union of the selected profiles. In every case the count is at most $8|S|$. Larger selections satisfy the inequality since there are only 39 entries.

For the upper bound take the following thirteen selections of provider indices, with $\{10\}$ repeated.

$$
\begin{gathered}
 \{7\},\ \{10\},\ \{10\},\ \{1,9\},\ \{5,11,16\},\ \{9,15,16\},\\
 \{0,5,7,13\},\ \{0,5,11,12\},\ \{0,7,13,14\},\ \{0,12,14,16\},\\
 \{1,4,7,14\},\ \{1,4,12,14\},\ \{1,4,12,15\}.
\end{gathered}
$$

Each nonempty test set is received at least eight times. The first finite check ranges over selections and the second over nonempty test sets. Thus every $q_Z$ occurs at least eight times on the left when the thirteen constraints are added. The right sides sum to $3\cdot1+2+2\cdot3+7\cdot4=39$, giving

$$
                         8\sum_Z q_Z\le39 .
$$

The 39 weights of $1/8$ attain this upper bound. The same constraints are still present after adjoining providers. The integral upper bound also follows, since five unit weights would violate this inequality.

Finally, the base has rank five. The upper bound was given after Theorem 2. For the lower bound, start with all rows uncovered, choose an uncovered row, and branch over the base profiles containing it. No branch covers all rows in four selections. The recursion is checked by induction on the remaining number of selections. The neighborhood-dependent choice in Section 6 therefore gives five by Theorem 2(2). A single column rules out a larger coefficient. □

### 7.1 Splitting the cost between horizontal and vertical service

Could a different library of auxiliary profiles recover the missing eighth? Han's independent-column model [11] motivates the question. Here the horizontal cover and the tags sent vertically are fixed separately for each provider before the other placements are known. The lemma concerns this particular split. It does not give an upper bound for the general projection framework of Wu and Peng [10].

Fix a positive integer $d$ and give each real row a tag among $r$ tags. In an auxiliary library of covering number at least $r$, choose a representative profile for each tag containing its whole class. For each provider $v$, fix a set $B_v$ of auxiliary profiles covering $P_v$ and a set $T_v$ of tags that includes the tag of $v$ if $v$ is real. Suppose

$$
                 |B_v|+|T_v|\le d\qquad\text{for all }v .
$$

**Lemma 10 (Fixed allocations).** Giving each tag class weight $1/d$ is feasible in the reception program on the target rows. On the eleven-row base every such allocation satisfies $8r\le39d$.

*Proof.* For a selection $S$ put $B_S=\bigcup_{v\in S} B_v$ and $T_S=\bigcup_{v\in S} T_v$. Let $L_S$ be the tags of classes entirely covered by $B_S$. Adjoining the representatives of all remaining tags covers $X$, so

$$
                    r\le |B_S|+r-|L_S|.
$$

In particular no tag class is empty, by taking $S=\varnothing$. Every received class has its tag in $L_S\cup T_S$. The number of received classes is at most $|B_S|+|T_S|\le d|S|$. Apply Theorem 9. □

The restriction to fixed sets $B_v,T_v$ matters. In Lemma 8, the very same real selection $\{7,0\}$ can call for different omissions depending on the occupied colors next door. The comparison $4<39/8<5$ concerns the specified test sets and allocations. It leaves open what other projection rules can achieve.

## 8. The cost of an incomplete projection

A projection may merge several placements while leaving some cells unserved. To determine how much of the saving is needed for repair, it is useful to keep track of the missing columns separately in each row.

**Corollary 11 (Row repair).** For either system in Theorem 2 satisfying its rank hypothesis, put $p=4$ or $p=5$, respectively. Let $S$ be any finite set of placements and let $E_x\subseteq R$ consist of the columns where $S$ fails to serve row $x$. Then

$$
                 p\gamma_H(R)\le |S|+\sum_{x\in X}\gamma_H(E_x).
$$

The coefficient one on the sum is sharp in both cases.

*Proof.* For each $x$ add a real placement of row $x$ in each column of a minimum set dominating $E_x$. This repairs every hole in that row. The size of the union is at most the displayed right side. Apply Theorem 2.

For sharpness let $H$ be edgeless and $|R|=m>0$. On the unextended eleven-row base use real providers 1 and 7 and exterior providers 13 and 14 in every target column. Their profiles are $39,384,1040,576$, respectively. There is no vertical service. Only row 3 is missed. The cost is $4m$ and the correction is $m$.

For nine rows use the following real and exterior masks, respectively.

$$
               (97,98,228,24,24,39,71,132,256),\qquad
               (23,57,156,202).
$$

The real incidence is symmetric. Only the singleton profile of row 8 contains 8, so every cover must use it. Each other profile has size at most four. Two could cover rows 0 through 7 only if they were complementary four-element sets, but no two masks in the lists sum to $2^8-1=255$. Thus the rank is at least four, and real rows $2,3,5,8$ attain this bound. Selecting just $2,3,5$ in each column misses precisely row 8. The cost is $3m$ and the correction is again $m$. □

## Formal verification

The development uses Lean 4.26.0 and Mathlib v4.26.0. The root `PaperII` imports the proofs and finite checks. Table 2 uses names relative to `Relative`. Finite certificates are checked in Lean. The tactic `decide +kernel` reduces closed tests in the kernel. Separate proofs justify the terminal implications and induction over the trees. The companion in `05_formalization/companion_en.pdf` links each result to its tests and soundness proofs. The repository audit covers 2,258 theorem declarations in 280 modules and reports only `propext`, `Classical.choice`, and `Quot.sound`.

### Table 2. Correspondence between the sections and the Lean development

| Section | Lean declarations |
|---|---|
| 1. Nine target rows | `Saturation.nineWitness`, `PaperII.extendWitness`, `PaperII.fullProduct` |
| 2. One-column tests | `PaperII.drawing`, `PaperII.decoded`, `System.nineCriterion`, `System.supportBound`, `System.representatives`, `PaperII.sixExterior`, `PaperII.indexedFive`, `FreeFive.arbitraryProduct` |
| 3. Projection | `Stock.minimal`, `Stock.cut`, `Stock.privateReal`, `Stock.replace`, `Stock.useful`, `omissions`, `Plan.project`, `Table.applyTable`, `System.universal` |
| 4. Reduction | `Saturation.memberIff`, `Physical.packing`, `Saturation.layoutSize`, `Saturation.coreDual`, `Saturation.middleGate`, `Saturation.finiteGate`, `PaperII.partition`, `PaperII.reduction` |
| 5. Final matrix | `PaperII.printedRows`, `Packets.Middle.split80`, `Packets.Shelter.bound`, `PaperII.nine` |
| 6. Exterior profiles | `FreeFive.check`, `FreeFive.sound`, `FreeFive.pair`, `FreeFive.receivers`, `FreeFive.receiver`, `FreeFive.pass` |
| 7. Reception | `AnchorTree.unrestricted`, `Reception.attainable`, `Reception.optimal`, `Reception.inherited`, `Reception.liftReception`, `Reception.liftLimit`, `PaperII.five` |
| 8. Repair | `System.repaired`, `repairFour`, `FreeFive.arbitraryRepair`, `sharpFour`, `PaperII.sharpBase`, `PaperII.four` |

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with developing and checking the arguments, formalizing the results in Lean, and preparing the manuscript. The author also used Claude (Anthropic) and Gemini (Google) to audit the mathematical results and review the manuscript. Certo Math 0.40.0, a tool for checking optimization certificates, provided an additional check of the fractional reception program restricted to the supports of the two displayed certificates. Lean verifies the inequalities for all selections and all nonempty test sets. The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.

## References

[1] J. P. Traverso Gianini. Two domination demands in Cartesian products and the role of signed cycles. Preprint 1.0 (2026). [github.com/jtraverso/two-domination-demands](https://github.com/jtraverso/two-domination-demands).

[2] V. G. Vizing. Some unsolved problems in graph theory. *Uspekhi Mat. Nauk* **23** (1968), no. 6, 117–134.

[3] B. Brešar, P. Dorbec, W. Goddard, B. L. Hartnell, M. A. Henning, S. Klavžar, and D. F. Rall. Vizing's conjecture: a survey and recent results. *J. Graph Theory* **69** (2012), 46–76. [doi:10.1002/jgt.20565](https://doi.org/10.1002/jgt.20565).

[4] B. Brešar. On Vizing's conjecture. *Discuss. Math. Graph Theory* **21** (2001), 5–11.

[5] L. Sun. A result on Vizing's conjecture. *Discrete Math.* **275** (2004), 363–366.

[6] B. L. Hartnell and D. F. Rall. Vizing's conjecture and the one-half argument. *Discuss. Math. Graph Theory* **15** (1995), 205–216.

[7] B. Brešar and D. F. Rall. Fair reception and Vizing's conjecture. *J. Graph Theory* **61** (2009), 45–54. [doi:10.1002/jgt.20366](https://doi.org/10.1002/jgt.20366).

[8] B. Brešar, B. L. Hartnell, M. A. Henning, K. Kuenzel, and D. F. Rall. A new framework to approach Vizing's conjecture. *Discuss. Math. Graph Theory* **41** (2021), 749–762. [doi:10.7151/dmgt.2293](https://doi.org/10.7151/dmgt.2293).

[9] K. Yu. A strict $149/200$ bound for domination in Cartesian products of graphs. Preprint, [aiXiv:2612.06076](https://aixiv.online/abs/2612.06076) (2026).

[10] P. Wu and Q. Peng. Constant-one projections and barriers for Vizing's domination conjecture. Preprint, [aiXiv:2612.03119](https://aixiv.online/abs/2612.03119) (2026). [Zenodo 24991422](https://zenodo.org/records/24991422).

[11] M. Han. Three results on Vizing's conjecture: certificates for domination number four, fractional clique partitions, and a packing bound. Preprint, [aiXiv:2611.03001](https://aixiv.online/abs/2611.03001) (2026). [Zenodo 24539624](https://zenodo.org/records/24539624).

[12] F. Doublet. Vizing's domination conjecture when both domination numbers are four. Preprint, [aiXiv:2612.06628](https://aixiv.online/abs/2612.06628) (2026).

[13] B. Brešar. Vizing's conjecture for graphs with domination number 3 – a new proof. *Electron. J. Combin.* **22** (2015), no. 3, P3.38. [doi:10.37236/5182](https://doi.org/10.37236/5182).
