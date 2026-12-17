# A recursive arithmetic ceiling for the two-colour stage

This is a paper proof. [UpperOrder.lean](TreeThree/UpperOrder.lean) and [UpperBound.lean](TreeThree/UpperBound.lean) verify termination and the conditional length bound for a variant of the recursion. The variant retains trailing empty slots, assigns a common budget to the children and uses a multiset of hidden children even in a fixed-arity slot. Its tree order compares the unrestricted slot, then list length, then finite slots from highest to lowest. The numerical expression below and the variant are distinct. The link to TREE(3) for the variant is now verified in [Horizon.lean](TreeThree/Horizon.lean). See [UpperVerified.md](UpperVerified.md) for its exact definition and two applications. It gives a finite numerical cutoff without searching through tree histories. There is no claim that it is sharp or that it improves a particular ordinal upper bound in the literature.

Use the [Friedman convention](https://fomarchive.ugent.be/2006-March/010279.html) and the [meet formulation](src/FriedmanOrderBridge.lean) of the game. At turn $n$ the number of vertices is at most $n$. Every embedding is injective, preserves colours and binary meets, and may move the root. Siblings are unordered.

The bound below is
$$
\boxed{\mathrm{TREE}(3)+1\le N=B(D,3),\qquad
 U=T(1\,;),\qquad D=T(1\,;M(U)).}
$$

Here $B$ is a recursion on natural-number codes for finite expressions. It uses only bounded loops on integers, arithmetic on codes, maxima of finite sets and recursive calls on strictly smaller expressions in a well-founded order. It does not call a tree embedding test. Section 5 turns $N$ into bounds on $W$ and $u$.

## 1. The expressions

Each expression denotes a set of values with a comparison $\le$ and a nonnegative integer cost $|x|$.

* $0$ denotes the empty set, and $1$ a singleton of cost zero.
* $A+B$ is a disjoint union. Only values in the same summand compare, and costs are inherited.
* $A\times B$ compares both coordinates and adds costs.
* $M(A)$ consists of finite multisets, including the empty one. Comparison requires an injection of occurrences with each source value below its assigned target value. Its cost is $\sum_i\max(1,|a_i|)$.
* $P=T(A_*\,;A_0,A_1,\ldots)$ consists of nonempty finite unordered rooted trees. The list of finite slots has finite support, padded with $0$. A node has a tag $h$ and a label from $A_h$. Tag $*$ allows any number of children. Tag $i\in\mathbb N$ requires exactly $i$ children. A node costs one plus the cost of its label, and tree cost adds over nodes.

For $T$, a source compares to a target if it compares to a child subtree of the target, or if the two roots have the same tag, the source label compares to the target label and the child forests compare as multisets of subtrees. This recursion is equivalent to a meet-preserving injection with corresponding tags and comparable labels. If roots match, images of different child subtrees occupy different child branches by preservation of meets. Conversely maps in separate branches glue with the root map. If the root moves, the entire image lies in a single child branch.

All syntax is literal except removal of trailing $0$ slots for $T$. Empty sums mean $0$, empty products mean $1$, and powers denote products. Fix right association. These expressions are finite integer lists with constructor tags and lengths, so ordinary pairing suffices to implement every syntax operation on natural numbers.

## 2. The opening reduction

The first singleton removes its colour forever. If the second tree is another singleton, all subsequent trees are monochrome and can use just the $*$ nodes of $D$. Otherwise turn 2 plays an edge $X\to Y$. Every later tree avoids a vertex of colour $X$ having a **strict descendant** of colour $Y$. The edge could map across an arbitrarily long path.

Collapse each $X$ having no $X$ ancestor, together with its descendant subtree, into a tag-0 node. Label it by the forest of its child subtrees with colours forgotten. Those subtrees have one fixed colour, the remaining colour other than $Y$, even if $X=Y$. They are values of $U$. All uncollapsed vertices have the colour other than $X$ and become tag-$*$ nodes with unit label.

The cost equals the original number of vertices. A comparison in $D$ expands into an original embedding. At matched terminals, send the two $X$ roots to one another and use the injected child forest to map the monochrome subtrees. Elsewhere use the tag-$*$ comparison. The disjoint branches preserve all cross-meets. Thus the turn-3 suffix becomes a bad sequence in $D$ with the same budgets. A bad sequence means no earlier value compares to a later one. Reflection suffices here. Some original comparisons may be lost, for instance a singleton of colour 1 entering the hidden child of $0\to1$ after the opener $0\to0$.

## 3. Finite families of smaller expressions

For an expression $P$ and budget $n$, define a finite set $R(P,n)$ by the rules below. Its required property is that for each $p$ of type $P$ of cost at most $n$, there is one $Q\in R(P,n)$ and a map $f$ from all values avoiding $p$ into $Q$ such that
$$
|f(x)|\le |x|,\qquad f(x)\le f(y)\ \Longrightarrow\ x\le y .
$$
Avoidance means $p\not\le x$. The choice of $Q$ may depend on $p$ but is fixed for the whole suffix. The rules and proof proceed by lexicographic induction on $(n,\text{syntax size of }P)$.

**Constants and sums.** Use $R(0,n)=\varnothing$, $R(1,n)=\{0\}$, and
$$
R(A+B,n)=
\{A'+B:A'\in R(A,n)\}\cup\{A+B':B'\in R(B,n)\}.
$$
Only the summand of $p$ needs to change.

**Products.** Include every
$$
(A'\times B)+(A\times B')
$$
for $a+b\le n$, $A'\in R(A,a)$ and $B'\in R(B,b)$. Take actual coordinate costs for $a,b$. Choose the first coordinate at which comparison fails and apply its avoidance map. The summand keeps track of that choice.

**Multisets.** Include every
$$
\bigoplus_{j=1}^r \big(A^{j-1}\times M(V_j)\big)
$$
for $r\ge0$, $\sum_{i=1}^r\max(1,n_i)\le n$ and $V_i\in R(A,n_i)$. Fix an enumeration $p_1,\ldots,p_r$ of the forbidden multiset and take $n_i=|p_i|$. For each $p_i$ in turn remove any still available target occurrence above it. Fix tie choices using ordinary finite codes. For a target avoiding $p$, this must fail at some first $j$, since success would produce an injection. No converse about greedy matching is needed.

Keep the $j-1$ removed occurrences as an ordered tuple. Every remaining occurrence avoids $p_j$ and goes through its map into $V_j$. Comparable outputs have the same $j$. Combining the tuple and multiset injections gives an injection of the original multisets, because the two groups are disjoint. Cost does not increase. When $r=0$ there are no survivors.

**Trees.** For $P=T(A_*\,;A_0,\ldots)$ use the following bounded choices.

1. Pick a tag $h$ with $A_h$ syntactically different from $0$ and a child count $r$. Require $r=h$ for a finite tag.
2. Pick a label budget $b\ge0$ and positive child budgets $n_1,\ldots,n_r$ with $1+b+\sum_i n_i\le n$.
3. Pick $C\in R(A_h,b)$ and $V_i\in R(P,n_i)$ for every $i$. Each $n_i<n$.
4. Copy $P$ and replace slot $h$ by $C$. For each $1\le j\le r$, append a new disjoint summand to slot $j-1$, leaving its former label type as the first summand. Use the following new summand
$$
\begin{cases}
 A_h\times M(V_j) & h=*,\\
 A_h\times (V_j)^{r-j+1} & h=r\text{ finite}.
\end{cases}
$$
Include the resulting expression in $R(P,n)$. In particular there are no additions when $r=0$.

To verify this rule, take the actual tag, label, child count and costs of $p$, with a fixed enumeration of its children. Choose the corresponding smaller expressions and maps by induction. Every subtree of a survivor avoids $p$, since the root may move. Encode the survivor recursively in its number of vertices.

* At a root of a different tag, keep the old label in its original summand and recurse on every child.
* At a root of the same tag whose label avoids the forbidden root label, use the map into $C$ and recurse on every child.
* Otherwise the labels permit a root match. Greedily match the forbidden children against the target children as above. At the first failure $j$, retain the $j-1$ matched target children as actual children, recursively encoded. Give this root tag $j-1$ and use the new summand, recording the original root label. The remaining children all avoid the forbidden child $p_j$. Apply the map into $V_j$ to these children and store the results in the new label. For a finite old tag there are exactly $r-j+1$ such children, so use any fixed enumeration as a tuple. For $*$ use a multiset.

No branch increases cost. A hidden child originally costs at least one, so even the minimum charge of one per multiset occurrence fits its budget.

For reflection, induct on the size of the original target tree, allowing arbitrary source survivors. A comparison diving into a retained child reflects into that original child. A root match uses the same summand on both sides, so both original tags agree. Original labels compare by direct comparison or by reflection through $C$. The retained children inject by induction. In the last case the hidden children separately inject by reflection through $V_j$ in the product or multiset. The two injections use disjoint branches, giving the desired original comparison. This proves the required property.

## 4. Why the numerical recursion terminates

Order constructor symbols by
$$
T>M>\times>+>1>0.
$$
Define $P\succ Q$ recursively if either of the following holds.

1. Some immediate argument of $P$ equals $Q$ or is $\succ Q$.
2. $P$ is $\succ$ every immediate argument of $Q$, and its constructor is higher, or **with that same argument condition** the constructors agree and the argument vector strictly decreases lexicographically.

For binary constructors use left then right. For $T$ compare $*$ first, then the **largest** finite index where the arguments differ. Padded zeroes count as arguments. Deciding the clauses needs only finite checks, since padded arguments coincide, and recursive comparisons decrease the total size of the two codes.

Call an expression accessible when no infinite descending chain starts there. The relation on accessible expressions is well-founded by definition. Argument vectors of accessible expressions for a fixed constructor are well-founded in the specified lexicographic comparison. For $T$, along a putative descending chain the $*$ argument must eventually stabilize. From then on the highest possibly nonzero index is bounded by the current support, since $0$ has no smaller expression. The remaining comparison is a fixed finite lexicographic one.

Now prove that every expression whose arguments are accessible is accessible. Induct first on the constructor and then on its vector of accessible arguments in these well-founded orders. For the current $P$ show every $Q$ with $P\succ Q$ accessible, by inner induction on the syntax size of $Q$. Clause 1 follows from the accessible argument of $P$. In clause 2 all arguments of $Q$ are accessible by inner induction because $P$ dominates each of them. The outer induction then gives accessibility of $Q$. Consequently $P$ is accessible. Structural induction gives accessibility of all codes, starting with the nullary constructors.

Every $Q\in R(P,n)$ satisfies $P\succ Q$. Use the same induction as in Section 3. For a sum the changed argument decreases. For a product each of the two new products decreases lexicographically and is dominated by $P$, which therefore dominates their sum. For $M(A)$ each $M(V_j)$ decreases, and $M(A)$ dominates $A$ and all the lower constructors built from the dominated arguments. For $T$, the old expression dominates $C$ through $A_h$ and dominates each $V_j$ by induction. Hence it dominates all the new labels built by sums, products and multisets from these and the old slots. Slot $h$ decreases and all additions lie strictly below it in the vector comparison. The constants satisfy the assertion directly.

The recursion
$$
B(P,n)=\max\big(\{n\}\cup\{B(Q,n+1):Q\in R(P,n)\}\big)
$$
therefore defines a natural number for every input. A controlled bad sequence of length $\ell$ starting at turn $n$ satisfies $n+\ell\le B(P,n)$ by induction on $P$ in this order. For the empty sequence this is immediate. Otherwise apply Section 3 to the first value and map the whole remaining sequence to one $Q$, preserving badness and all budgets from $n+1$ onward. Apply induction to that sequence. Section 2 now gives the boxed bound, also valid for plays of length below two since $B(D,3)\ge3$.

## 5. Inverting the known final stages

Use the clocks and tower convention from [Barstein, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18) and [the verified results](Results.md). Thus $b_0=2$, $b_{i+1}=2^{b_i}$, and $\mathrm{TREE}(3)+1=4b_{h-3}$. Let $E_3$ be the [descending fork calculation](TreeThree/Layers.lean) and $C(d,t)$ the [decreasing list width calculation](TreeThree/Cascade.lean), both specified arithmetically in [Construction.md](Construction.md). Put
$$
G(t)=\max_{0\le d\le\lfloor(t-4)/12\rfloor} C(d,t) \quad(t\ge4).
$$
The verified lower construction gives $G(W)\le u$ by Cascade.gain, and $E_3(u)\le h$ by Layers.height. Only attainability is needed. Compute
$$
\begin{aligned}
H_{\max}&=\max\{s:3\le s\le N,\ 4b_{s-3}\le N\},\\
U_{\max}&=\max\{s:7\le s\le H_{\max},\ E_3(s)\le H_{\max}\},\\
W_{\max}&=\max\{s:4\le s\le U_{\max},\ G(s)\le U_{\max}\}.
\end{aligned}
$$
Successively $h,u,W$ witness membership in these three sets. Here $4b_{h-3}\ge h$, $h\ge u\ge W$, and the established starting estimate gives $W\ge7$. Thus $u\le U_{\max}$ and $W\le W_{\max}$. For $s\ge7$ the descending calculation spends at least one turn and $G(s)\ge C(0,s)=s+1$, so $W_{\max}<U_{\max}<H_{\max}$. No monotonicity assumption on $G$ is needed. These finite search limits are still far beyond practical evaluation.

## Method and references

The use of norm-decreasing or norm-preserving reflecting maps, residuals and descent follows the approach of [Schmitz and Schnoebelen, §§2–3](https://arxiv.org/pdf/1103.4399#page=6) for Higman-type bounds. The constructor order is modeled on the [lexicographic path order discussed by Gallier, §11](https://www.cis.upenn.edu/~jean/kruskal.pdf#page=57). [Weiermann's quantitative Kruskal paper](https://doi.org/10.1006/jsco.1994.1059) gives background on Hardy hierarchy bounds for terms over a finite signature. A finite collection of fixed-arity symbols alone would require additional work to encode arbitrarily large unordered branching with the right direction of reflection and the correct costs. The mixed-arity residual rule, its finite-support argument order and the two-colour opening reduction were derived here. The proof above does not require an ordinal calibration or any assertion of priority.

