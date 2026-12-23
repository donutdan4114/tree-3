# Exact comparisons in D by the skeleton of zeros

This is a paper argument with finite tests. It concerns the [D opening](Single.md) in the colour game. Every tree has at least one zero, zeros are pairwise incomparable and each has at most one child. Embeddings preserve labels and binary meets, are injective and may move the root. Write $z(T)$ for the number of zeros and $U$ for the poset of nonempty all-1 trees under the same embeddings. Call 1 green.

## Deleting unused zeros

Treating zeros as opaque tags can miss comparisons. The tree $1(0,1)$ enters $1(0,01)$ because the green leaf can go below the spare zero.

For a nonempty subset $Z$ of the target zeros, let $T|Z$ delete every other zero, splicing its sole child upward if present. The retained vertices are meet-closed. A deleted vertex cannot be the meet of two incomparable vertices because its degree is at most one. Thus meets in the projection are the original meets. Its size is $|T|-z(T)+|Z|$.

**Projection rule.** If $z(S)=k$, then
$$
S\preceq T \quad\Longleftrightarrow\quad
\exists Z,\quad |Z|=k,\quad S\preceq T|Z.
$$

For necessity keep exactly the zeros hit by the embedding. For sufficiency compose with inclusion. No choice is possible when $k>z(T)$. In the example above, keeping the first zero gives $1(0,1)$, while keeping the second gives $101$. Only the first works for the indicated source. For source $01$ only the second works.

## Equal zero counts

Take the union of all paths from the root to zeros. Suppress the vertices with exactly one child in this union, including those above the first fork. The remaining **skeleton** is an unordered rooted tree with zeros as leaves and green nodes of arity at least two. A lone zero is a possible skeleton. Record three types of decoration.

* Every branching vertex has a bag of pure green child trees outside the path union.
* Each edge has a word of such bags at its suppressed vertices in top-to-bottom order. A further word records the stem above the skeleton root. An empty bag still costs a letter.
* Each zero carries either no payload or its one green child tree.

Count each skeleton vertex and each word letter once, then add the sizes of all trees in bags and payloads. This gives exactly the original size.

**Product rule.** For equal zero counts, comparisons require a skeleton isomorphism. For some such isomorphism the corresponding bags must compare by injections with componentwise embedding, the words by subsequence with that bag order and the payloads by $U$ with an extra least element for absence.

Indeed the zeros match bijectively. Every green skeleton vertex is the meet of a pair of distinct zeros. Every target pair has a source pair, so the correspondence of these vertices is bijective too. Meet preservation and injectivity reflect ancestry. Thus the reduced skeletons are isomorphic and the suppressed paths map in order along the corresponding edges or stem. At each matched green vertex every target branch containing a zero is already used by a source branch containing a zero. Other source children must use distinct pure green branches. The payload condition follows below each matched zero. Conversely assemble the indicated maps. Different child branches stay distinct at their matched parent, preserving all cross-meets.

Consequently the one-zero layer is exactly
$$
(\operatorname{Bag} U)^* \times U_\bot .
$$
For fixed $k$ the layer splits into finitely many incomparable skeletons. Each has at most $2k-1$ vertices. Its decorations form a product modulo the skeleton's automorphisms. Arbitrary sibling ordering could wrongly exclude a match. After a prefix consisting only of one-zero patterns, a target survives exactly when each of its $z(T)$ one-zero projections avoids those patterns under the displayed product order.

## A smaller closure and scheduling test

A fibre means all trees having one fixed skeleton. Suppose a finite selection $I$ is already an ideal within each fibre. It is a D ideal precisely when **each fibre-maximal tree with at least two zeros stays in the selection after any single zero deletion**.

For the nontrivial direction, take $X$ below a maximum $Y$ in its fibre. Deleting a zero of $X$ and the corresponding zero of $Y$ preserves their embedding. The projected trees have equal zero counts and therefore the same skeleton. Closure in that fibre gives the deletion of $X$. Iterate and apply the projection rule to get every D predecessor.

For the [scheduling profile](ProfileResearch.md), project each fibre maximum $Y$ onto all its nonempty zero subsets. Give each resulting record the weight $|Y|$, including the full projection. For each $X\in I$ take the largest weight among records in its own fibre above it. This is exactly the maximum size of a selected supertree of $X$. Every record witnessing a weight lies below its generating maximum. Conversely any selected supertree can be extended to a maximum in its fibre and then projected to the zeros occupied by $X$. Counting weights at most $j$ now gives the ready count at turn $j$.

Projections can be shared by propagating weights one deletion at a time in decreasing zero count, keeping the larger weight on identical records. A record dominated in the same fibre by one of at least its weight may be dropped before further projection by the same deletion argument. This shortcut does not justify ordering the play by zero count. The budget couples all fibres. A method to optimize the fibre maxima simultaneously is still missing.

## Checks

Run `python3 -B tools/d_skeleton.py` with Python 3.10 or later. The [script](tools/d_skeleton.py) compares direct root matching or diving with the projection and product rules on every ordered pair through seven vertices. There are 751 trees in 14 skeletons.

| Source zeros relative to target | Pairs | Embedding exists |
|---|---:|---:|
| Equal | 181,207 | 6,547 |
| Fewer | 191,397 | 6,400 |
| More | 191,397 | 0 |

All 564,001 tests agreed. Through five vertices, the script also checks 171 candidate unions of fibre ideals against direct closure. The 143 closed candidates give identical maximum supertree sizes by direct comparison, by projection from fibre maxima and by one-deletion propagation with dominated records removed. These are finite checks. No optimal length or improved TREE(3) bound follows from them alone.
