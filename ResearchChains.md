# A shared short construction for the two J openings

**Status.** This proposal has [finite checks](tools/automata_experiment.py). The [verified version](TreeThree/EThree.lean) covers J₁, J₂ and L₂ with one 26-move prefix. See the [proof guide](Single.md) for the completed comparison. The particular argument below remains a draft.

In $D$ each tree has a 0, zeros are incomparable, and every zero has at most one child. In $E$ each tree has a 0 and avoids $01$ and $000$. The latter condition on the two patterns means that every maximal 0-component is a star with its centre above its leaves, possibly a singleton, and has no 1 below it. Use strings for paths and parentheses for unordered children. All embeddings preserve labels and binary meets and allow root movement.

Suppose the first turn of an $E$ play at turn 4 is one of

$$
 J_1=1(0,0,1),\qquad J_2=1(0,1,1).
$$

Each subsequent term avoids this fixed pattern. For either choice, an $E$ play of length $m\ge 1$ can be transformed into a $D$ play of length $26+5(m-1)$. The construction uses a single list at selected vertices and the same prefix in both cases.

## Coding a term

Call the original 1-vertices old. Replace each 0-star of size $k\ge1$ by a marker $M(k)=01^k$, one zero followed by exactly $k$ ones on a path. In particular, a pure 0-star becomes just this marker.

At an old vertex with one or more direct markers and at most one old child, group the direct markers into one list. A list is a 1-leaf when empty. Prepending a marker gives a 1-root with the marker and the previous list as its two children. Choose any order and use it consistently across the copies. Keep the old child when present. Add a dummy 0-leaf, then complete the children according to this table.

| Original old children | Extra 1-leaves | Final degree | Branches containing a 0 |
|---|---:|---:|---:|
| None | 2 | 4 | 2 |
| One with no 0 below it | 1 | 4 | 2 |
| One with a 0 below it | 0 | 3 | 3 |

Leave the direct markers at every other old vertex ungrouped. Give each original 1-leaf three fresh 1-leaves. If the root of a mixed term still has degree one, give it one extra 1-leaf.

Make five copies by prepending $4,3,2,1,0$ unary 1-ancestors to this code, in that order. Every copy belongs to $D$. The copies decrease strictly in size. For an input of $n$ vertices, each copy has size at most $5n+5$. A star of size $k$ pays at most $k+2\le3k$ for its marker and a possible list node. An old vertex pays at most five for itself, a possible list terminator and dummy leaves, or its leaf protection. The root adjustment and padding add at most five.

## Why a comparison of copies gives an original comparison

A nongrouped old vertex of degree at least three has at most one branch containing a 0. To check this, first suppose it has no direct markers. Two mixed branches and another old child would give $J_1$. Even one mixed branch and two other old children would give $J_2$. If direct markers are present there must be at least two old children. This is excluded by $J_2$ avoidance. In the $J_1$ case there can be only one direct marker and no mixed old child, since two branches containing a zero would leave another old child. Leaf protection and the root adjustment preserve the assertion.

Every old vertex has a descendant, possibly itself, of degree at least three. Follow old children until reaching a protected leaf or a grouped vertex. Below the old vertices, the markers, lists and dummy leaves have maximum degree two. Thus old vertices cannot map into those parts. The root of a mixed code before padding has degree at least two, so it cannot land on any padding vertex. Its old descendants therefore also map to old vertices. A mixed code cannot enter the code of a pure term.

A marker must map to a genuine marker, since a dummy zero has no 1 below it. Comparison of markers requires $k\le l$ for their sizes before encoding. In particular a pure source term can be recovered immediately.

For a mixed source, the degree and zero-branch counts force grouped vertices to match grouped vertices of the same final degree. A degree-four grouped vertex needs degree at least four and two zero branches. A degree-three grouped vertex needs three zero branches. Neither condition holds at a nongrouped vertex. Any actual old child of a grouped source vertex must use the only branch at its image containing old vertices. In the degree-three case this consumes the mixed branch. The list has a 1 above a zero, so it cannot use the dummy zero or a pure 1-branch. Hence the source list maps into the target list at that very parent.

Such a comparison of lists gives a subsequence injection of marker sizes. The first source list node must land on a binary node of the target list, possibly skipping some entries. If the source continuation is nonempty it has a 1 above a zero, so it cannot use the marker arm. This forces the current marker to match the current marker and the argument continues. At the final item only one qualifying marker anywhere in the remaining target list is needed. Thus even a swap of the final two arms does no harm.

Expand the matched groups back to direct components using these injections. Their meets with one another are the matched old parent, and the original old child, if any, uses a distinct branch. Each ungrouped source marker uses only one branch at its parent's image and can be restored to a component within that branch. If a target list occupies the branch, only this one source arm can use it. At earlier old ancestors the distinct branches are unchanged. Within each matched star use the centre and an injection of its leaves, possible by the size comparison. This gives an embedding of the original terms with all binary meets preserved.

## The common prefix

All copies avoid the four patterns

$$
 01(1,1),\quad 1(0,0,0,0),\quad 1(0,0,0,1),\quad 1(01,01,01).
$$

Below a zero there is only a path. Only a degree-three grouped vertex can have three branches carrying a zero, and one of them is a dummy leaf. This proves the exclusions.

In the table $1^c$ in a child list means $c$ separate 1-leaves. Use $V=M(1)=01$.

| Turns | Terms |
|---|---|
| 4 | $01(1,1)$ |
| 5 | $1(0,0,0,0)$ |
| 6 | $1(0,0,0,11)$ |
| 7 | $1(V,V,0,1)$ |
| 8–10 | $1(V,0,0,1^c)$ for $c=3,2,1$ |
| 11–17 | $1(0,0,0,1^c)$ for $c=7,\ldots,1$ |
| 18–29 | $1(M(k),V,V)$ for $k=12,\ldots,1$ |

Each term contains one of the four excluded patterns, belongs to $D$, and fits its turn. The first two need a fork below a zero or four zero branches. The third needs an extra two-vertex 1-arm beside three zero arms. During turns 7–17 the number of nonterminal zeros decreases, then the count of extra leaves decreases for fixed nonterminal count. Those terms need at least four branches at a vertex. The final row has degree three and decreasing size. This proves legality.

For the term on original turn $5+i$ the first new turn is $30+5i$, which funds $5(5+i)+5$. The comparison argument rules out an embedding into a later block. This proves the conditional length comparison.

The experiment checks all pairs of inputs of sizes 1 through 6 avoiding the same $J_i$, with 163 inputs and 26,569 ordered pairs for each $i$. It compares unpadded sources with maximally padded targets. By transitivity this tests the implication for every padding pair. It also checks the prefix itself, its exclusion from those targets and the cost bounds. Run `python3 tools/automata_experiment.py`.

## A partial observation about simpler chains

For the original chain construction of [WCompare.md](WCompare.md), use its marker of total size $k$ rather than $M(k)$ above. A 1 above a zero in a mixed code must be an old 1. Each nonterminal zero indicates an original star of size at least two. Consequently the following size-five patterns are absent when the given first term has already been played.

| First term | Missing pattern |
|---|---|
| $1(0,0,1)$ | $1(0,0,10)$ |
| $1(00,1)$ | $1(01,10)$ |
| $1(0,11)$ | $1(0,110)$ |
| $11(0,1)$ | $11(0,10)$ |
| $1(1,10)$ | $1(10,10)$ |

Each witness in a mixed code would give the first term by retaining old 1s and replacing the represented components. No pure code supplies a 1 above a zero. This observation alone does not fund the chain replay. After playing $01(1,1)$ at turn 4 and the missing pattern at turn 5, all extensions of either are forbidden. A further argument would be needed to afford the initial blocks. This last table gives no alternative reduction of the K and L cases.
