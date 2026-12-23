# A candidate proof that one opening suffices for W

**Status.** [OpeningTwo](TreeThree/OpeningTwo.lean) verifies the reduction to D and E. [OpeningFour.split](TreeThree/OpeningFour.lean) verifies that the 14 cases below suffice, including coverage of every smaller legal fourth move. The comparison between D and E remains a paper argument, with no Lean proof or independent review. See [alternate packages](ResearchPackages.md) and [a shorter J argument](ResearchChains.md). It concerns only the first colour game, in which every tree contains a 0.

Let $D$ be the class avoiding $00$ and $0(1,1)$, and $E$ the class avoiding $01$ and $000$. In both classes require at least one 0. Write $P_t$ for the maximum number of moves from turn $t$. I obtain

$$
P_4(D)>P_4(E),\qquad W=4+P_4(D).
$$

In particular one can begin with $00$ on turn 2 and $0(1,1)$ on turn 3, after the singleton in the third colour. This reduces the opening search. **The maximum in D is still unknown.**

In D the zeros form an antichain, each with at most one child. In E the maximal pure 0-components are whole subtrees, each a star including possibly the singleton. Call their vertex counts their sizes. The vertices above and between these components are 1s. As throughout, an embedding is an injection preserving labels and meets and the root may move.

## Strategy

Fix a longest E play. Its first move has size four. Indeed, each smaller tree admits a one-vertex extension in E. If its root is 1 add a 1-leaf there, otherwise add another 0-leaf to the star. Such an extension could be inserted just before the smaller tree by transitivity, contradicting maximality.

Call the first move $X$. We discard $X$, play a preliminary sequence in D, and replay the remaining E terms in D using blocks of decreasing sizes. An embedding from an earlier block to a later one will imply an embedding of the corresponding E terms. Preliminary terms cannot enter any code. In each case the resulting D play is strictly longer.

Here are all possible $X$, using strings for paths and parentheses for children. To check completeness, the unlabelled shapes of size four are a path, a three-leaf star, a unary root over a fork, or a fork with one arm extended. Place the descendant-closed set of zeros on each, excluding three zeros on any path and the empty set.

| Construction | First move $X$ |
|---|---|
| Chains | $0(0,0,0)$, $10(0,0)$, $1100$, $1110$, $1(0,0,0)$, $11(0,0)$, $1(0,00)$, $1(0,10)$ |
| Packages J | $1(0,0,1)$, $1(0,1,1)$ |
| Packages K | $1(00,1)$, $1(0,11)$ |
| Packages L | $11(0,1)$, $1(1,10)$ |

## 1. Chain construction

For mixed trees replace each 0-component of size $k$ by a chain of size $k$ beginning with 0 and continuing with 1s. Protect each original 1-leaf by adding two 1-leaves below it. Finally add $2,1,0$ extra 1-leaves to the original root for the three successive copies.

A source zero must hit a target zero, and its following chain fits only if the corresponding component size weakly increases. A protected original 1-leaf must hit a branching 1, so cannot land on an extra leaf or inside a replacement chain. Every other original 1 lies strictly above such a leaf or a zero and also has to hit an original 1. We can therefore retain the map on the original 1s and use the recorded size comparisons to embed the original stars. Cross-meets are preserved because their attachment branches are unchanged.

Except for the case $X=0(0,0,0)$, represent a pure 0 tree of size $k$ by three chains beginning at 0 of sizes $3k,3k-1,3k-2$ in that order. These reflect comparison between pure terms, and comparison into a mixed term still requires a target component of size at least $k$. A mixed code cannot enter a pure code since it has a 1 above a zero. In the exceptional case all component sizes are at most three, including those of pure terms. Give each pure term just one copy, the chain of size $k$.

### The missing pattern

Let $Q(h,b,c)$ have a chain of $h$ ones ending at the parent of one branch $01^c$ and $b$ additional single 0-leaves. If $h=0$, take just $01^c$ with $b=0$. The following patterns are absent from every code.

| $X$ | $(h,b,c)$ | Reason |
|---|---|---|
| $0(0,0,0)$ | $(0,0,3)$ | All component sizes are at most three. |
| $10(0,0)$ | $(1,0,2)$ | A 0-component under a 1 has size at most two. |
| $1100$ | $(2,0,1)$ | A 0-component under two 1s is a singleton. |
| $1110$ | $(3,0,0)$ | No zero has three 1-ancestors. |
| $1(0,0,0)$ | $(1,2,0)$ | Three zero branches at a 1 would already be present in the original. |
| $11(0,0)$ | $(2,1,0)$ | The same holds for two zero branches at a nonroot 1. |
| $1(0,00)$ | $(1,1,1)$ | A nonsingleton 0-component cannot coexist with another 0-component. |

In the last row two distinct components would meet at a 1. For the eighth case $X=1(0,10)$ the missing pattern is $X$ itself. In a mixed code each zero represents an original component root and all its strict ancestors are original 1s, so a witness in a code would persist in the original tree. In all rows the added pure 1-leaves introduce no new ancestors or meets of zeros. In addition, every code avoids $01(1,1)$, since below any zero there is only a chain.

### Preliminary turns 4 through 18

Use the row's $h,b,c$. Write $A(F)$ for $Q(h+1,b,c)$ with the listed forest $F$ added as extra children at the parent of the distinguished branch $01^c$. Here $k$ copies of a leaf mean distinct siblings.

| Turns | Terms |
|---|---|
| 4 | $01(1,1)$ |
| 5 | $Q(h,b,c+1)$ |
| 6 | $Q(h+2,b,c)$ |
| 7 | $A(11)$ |
| 8 | $A(0,0,0)$ |
| 9–11 | $A(0,0,\text{two, one, then zero extra 1-leaves})$ |
| 12–17 | $A(0,\text{five, four, …, zero extra 1-leaves})$ |
| 18 | $A(\varnothing)$ |

All terms from turn 5 on contain the missing pattern, and all have only chains below zeros. Turn 5 needs a longer chain below a zero than any later term. Turn 6 needs greater zero depth. Among the $A$ terms zero depth forces the last 1 of the initial chain to match. The distinguished branch of positive tail length, when present, is uniquely forced. The extra $11$ at turn 7 cannot fit in the remaining arms later. Thereafter first the total number of zero arms and then the number of pure 1-leaves decrease lexicographically. Sizes fit the indicated turns, since the base for $A$ costs five.

For $X=1(0,10)$ use the same schedule with these substitutions. On turns 5 and 6 play $1(0,101)$ and $111(0,10)$. For turns 7–18 take $A(F)=11(0,10,F)$, with the listed arms of $F$ attached individually. The term at turn 5 needs a nonterminal zero, and the one at turn 6 needs a deeper zero. In the remaining terms the unique branching vertex must match and the $10$ arm must use the corresponding arm to reach a zero below an additional 1. Thus the same descending-arm check applies.

### Budget

A mixed term of size $n$ has at most $n-2$ original 1-leaves, so each code costs at most $3n-2$. Pure terms cost at most $3n$. For the term at original turn $5+i$ the first new turn is $19+3i$, except for a loss of two turns for each earlier pure term in the exceptional case. There are at most three such pure terms, since their sizes are distinct. Even with that loss the first turn is at least $13+3i$, enough for mixed terms and for the exceptional pure terms of size at most three. With no loss it also covers the ordinary pure terms. This concludes the eight chain cases.

## 2. Binary packages

For the remaining six cases we can afford a larger linear overhead. We first describe the common coding device. All vertices of the binary list code are 1s.

A level-zero object is a positive integer $k$, encoded by a chain of $k$ vertices. A level-$r$ object for $r>0$ is a finite list of level-$(r-1)$ objects. Its empty list is the complete binary tree of edge height $r$. Prepend an item by making a binary root with its code and the previous list code as children. Denote these constructors by $L_r$. Write $L_1(S)$ for a list of positive integers. Unordered input collections may be listed in any order.

**Reflection lemma.** An embedding between level-$r$ codes implies componentwise inequality for numbers at level zero, and subsequence comparison with recursively comparable entries for lists. To see this, the largest edge height of a complete binary tree embedding in a code is exactly its level. For a leaf that height is zero. For a unary node it is the child's height. For binary children of heights $a,b$ it is $\max(a,b,1+\min(a,b))$, by matching at the node or entering a child. Thus adding an item of height $r-1$ to a list of height $r$ preserves height $r$. A nonempty source list cannot enter the target terminator by size. It cannot enter an item by height. At a matched list node its continuation must use the continuation branch by height, forcing the item to match the item. Skipping initial target entries is possible and gives exactly the implication needed. In particular equal-length lists compare entry by entry. The size of a list is $2^{r+1}-1$ plus the sum over its entries of one plus their encoded sizes.

A **package** is a 0 with this binary code as its sole child. We may insert unary 1s between that 0 and the binary list. These do not alter reflection for positive-level lists, since the root of every such list is binary and cannot map into the unary padding. A code having more than one package can use the padding on any one chosen package.

When an ordinary upper tree of 1s is retained, protect each original 1-leaf by giving it three new 1-leaves. The protected vertex has degree three, so cannot enter a binary package or its padding. Other original 1s have a protected leaf or a zero below them. They cannot enter the region strictly below a zero, and cannot enter a dummy leaf. Thus all retained 1-vertices map to retained 1-vertices. Distinct packages have distinct zeros. A package collecting several original siblings needs a further check. The image of its parent must be the actual parent of the target package, or the original cross-meets could be lost. We verify this in each use below. A package representing a single original child does not by itself need that condition, since the branch containing that one child may skip intervening vertices.

### J. Matching attachment points

For each retained 1-vertex, replace its nonempty collection of immediate 0-child components by one package $L_1(S)$, where $S$ lists their sizes. Protect the original 1-leaves as above. Encode a pure 0 tree of size $k$ by the root package $L_1([k])$. Pure to mixed comparison requires a component of sufficient size, and mixed into pure is impossible since a mixed code has a 1 above a zero.

**When $X=1(0,0,1)$.** If at least two components are grouped at a vertex, that vertex has no other kind of child, by avoidance of $X$. Given an embedding of codes, move the image of each such source vertex down to the immediate parent of the corresponding target package. This is a retained 1-vertex. The old image was a weak ancestor of that parent. Only the package lay below the source vertex, so the move does not pass any other retained image. Each ancestor comparison and each meet with an incomparable vertex stays unchanged. The moved vertices are pairwise incomparable, so the moves are compatible. Now expand their packages by the component injections from the reflection lemma. At vertices carrying just one component, its corresponding target component remains inside the assigned branch.

Every code in this case avoids both $1(0,0,0)$ and $1(0,0,1)$. Indeed a retained vertex has at most one immediate package. If two branches contain zeros and a third branch exists, either the third branch is pure 1, or at least two of the three branches start with an original 1. In both situations choose an original 1 in one branch and zeros from the two others, contradicting avoidance of $X$.

**When $X=1(0,1,1)$.** Each retained vertex carrying a package has at most one original 1-child. We distinguish two kinds of such vertices with extra pure 1-leaves.

* If that child has a zero below it, add one dummy 1-leaf. The resulting vertex has degree three, with a package, a mixed branch and a dummy leaf.
* Otherwise add enough dummy 1-leaves to reach degree four. There is just one zero-bearing branch, the package.

Any other retained vertex with a zero below it has degree at most two. Indeed, with no immediate package, three original 1-children would supply $X$. The new leaves do not affect the argument that original vertices cannot hit dummy leaves. A vertex of the first kind has to hit another of the first kind, since it needs degree at least three and two distinct zero-bearing branches. Its mixed branch cannot enter the target package, since it has a 1 above a zero. Thus the package matches the immediate package. A vertex of the second kind needs degree at least four and a zero descendant, forcing the second kind. Its package likewise has to hit the immediate package. In each case a package expands at matched parents. The injection of items then recovers all original sibling meets, and branches to retained vertices stay distinct.

In this case the codes avoid $1(0,0,0)$, $1(0,0,11)$ and $1(0,0,1,1)$. The only possible vertex of degree at least three with two zero-bearing arms is of the first kind, whose third arm consists of one leaf.

The degree condition is important here. Without the extra leaves an attachment carrying several zeros could slide down a target branch while the image of its parent stayed higher to accommodate a different branch. Grouping the components alone would not justify reflection.

### K. No 1 above a nonterminal zero

For $X=1(00,1)$, first set aside mixed trees in which all zeros are leaves. Keep those trees literally, with the protection of original 1-leaves. For every other mixed tree choose a nonsingleton 0-component. Every 1 must be comparable with its root, since otherwise their meet would give $X$. All 1s are therefore its ancestors, a chain. At each 1 on this chain record the list of its direct 0-component sizes.

For $X=1(0,11)$, at any 1 with a zero below it each pure 1-child subtree must be a singleton. Follow the chain of 1s while there is exactly one zero-bearing child and that child has label 1. At the stopping vertex each zero-bearing 1-child has only 0-children. Indeed if such a child exists then another branch carries a zero, so any 1-descendant of that child would give $X$. Thus the whole mixed tree is again described by a chain with data at its vertices.

For both cases use the following common records to encode trees not set aside. At a chain vertex let $a$ count its pure 1-leaf children, $S$ list the sizes of its direct 0-components, and $S_1,\ldots,S_b$ list the corresponding forests below any extra zero-bearing 1-children at the stopping vertex. In the first case $a=b=0$ throughout. Use a level-three record with exactly four entries

$$
L_3\big[
L_2[L_1(B)],\ L_2[L_1([a+1])],\
L_2[L_1(S)],\ L_2[L_1(S_1),\dots,L_1(S_b)]
\big].
$$

Use $B=[1,2]$ for mixed trees. Represent a pure 0 tree of size $k$ by one record with $B=[2,1]$, $a=b=0$, $S=[k]$. Place the list of records in order from top to bottom in a single level-four package at the root. The two choices of $B$ are incomparable. Equal record arity forces the four fields to match in order. A subsequence match of records gives an original embedding by matching the chain vertices, their direct branches, and the extra child groups field by field. A continuing chain uses a separate child from all the data branches at its vertex. This also covers a final source record mapped above the final target record.

A set-aside tree has a 1 above a zero, which is impossible in a root package. A root package has a nonterminal zero, which is impossible in a set-aside tree. Hence there is no cross-comparison. Every K code avoids $101$.

### L. No zero below two 1s

**When $X=11(0,1)$.** A mixed child subtree of the root has every 1 comparable with every 0. Otherwise their 1-meet has a strict 1-ancestor, giving $X$. Thus that subtree is a chain of $a\ge1$ ones above a nonempty forest of 0-components with sizes $S$. An immediate 0-child of size $k$ has the same description with $a=0$ and $S=[k]$.

Keep the mixed root and its pure 1-child subtrees, protecting their original leaves. Group all remaining child branches in one package attached to the root. The package is a level-three list of records

$$
L_2[L_1([a+1]), L_1(S)].
$$

Encode a pure 0 tree of size $k$ by a root package with the single record for $a=0$, $S=[k]$. Record comparison increases $a$ and injects the component sizes into sufficient target sizes. For $a>0$ match the last source 1 to the last target 1 and fit the previous chain above it. For $a=0$ use a target 0-component of sufficient size. The unique package in a mixed code has exactly one strict ancestor. An embedding of mixed codes therefore matches the roots, which are precisely the parents at which the package expands. Distinct list records correspond to distinct root branches. This proves reflection, including pure into mixed. Mixed into pure is impossible.

**When $X=1(1,10)$.** At any vertex with a mixed 1-child there can be no other 1-child, since that child and the mixed branch would give $X$. All mixed vertices thus form a chain ending at a vertex which may have arbitrary pure 1-child subtrees. Along the chain write $S_1,\ldots,S_r$ for the lists of direct 0-component sizes, where $r\ge1$ and $S_r$ is nonempty.

Use a 1-root carrying the pure 1-child subtrees of the last chain vertex, with the same leaf protection. Attach a single package with the following level-four binary code. The first field is a type tag, the second records the chain before the last vertex, and the third records the data of the last vertex.

$$
L_4\big[
L_3[L_2[L_1(B)]],\
L_3[L_2[L_1(S_1),\ldots,L_1(S_{r-1})]],\
L_3[L_2[L_1(S_r)]]
\big].
$$

Use $B=[1,2]$ in the mixed case. For a pure 0 tree of size $k$ use only a root package, with $B=[2,1]$, $r=1$, $S_r=[k]$. Tags exclude cross-comparison. Between mixed codes the package forces the roots to match as before. The fixed three fields force the last source chain vertex to correspond to the last target chain vertex, where the pure branches match. The preceding chain vertices can be placed in order using the subsequence injection of the second field. Direct 0-components are expanded in distinct branches at the selected chain vertices, so their meets and the meets with the continuing chain are correct. Pure codes reflect comparison of $k$.

Every L code avoids $110$ because all zeros have depth at most one.

### Sizes and repetitions

Before padding, all these constructions cost at most $256n$ on an input of size $n$. For example in K each record has one level-three list, four level-two lists and $3+b$ level-one lists. The list size rule gives exactly

$$
(15+4)+4\cdot7+(3+b)+3(3+b)+(3+2)+(a+1+1)
+\sum_{k\in S}(k+1)+\sum_{i=1}^b\sum_{k\in S_i}(k+1)
$$

vertices. There are at most $n$ records, the sum of all $a$ and $b$ is at most $n$, and all component sizes together sum to at most $n$. Adding the level-four terminator, one list node per record and the zero still fits $256n$. J uses at most $n$ level-one lists, with at most three extra leaves per original vertex. The first L construction uses one level-three list with at most $n$ level-two records each consisting of two level-one lists. The second L construction uses one level-four, three level-three, three level-two and $r+1$ level-one lists. Their total sizes are bounded by $128+10n$, including the tag and the package root. In both J and L the total sizes of zero components and any recorded chain lengths sum to at most $n$. At most $4n$ upper vertices including leaf protection suffice in each case.

Make 256 copies of each term by adding $255,254,\ldots,0$ unary 1s on the selected package edge. For the set-aside K terms with only terminal zeros, instead add that many extra pure 1-leaves at the root. No protected original vertex can enter such an extra leaf. Each block has strictly decreasing size. Its codes cost at most $256n+255$.

### Preliminary moves for the packages

Here $z$ is a single zero, $v=01$, and $o$ is a single 1. A notation such as $o^k$ in a **child list** denotes $k$ separate leaf children. Strings elsewhere still denote chains. Each line supplies seven terms for turns 4 through 10.

* For the first J case use $1(z,z,z)$, $1(z,z,11)$, $1(v,v,o)$, then $1(z,v,o^k)$ for $k=3,2,1$, then $1(z,z,o)$.
* For the second J case put $R=01(1,1,1)$. Play $1(z,z,z)$, $1(z,z,11)$, $1(z,z,o,o,o)$, $1(z,z,o,o)$, $1(z,R)$, $11R$, $1R$. Here $11R$ and $1R$ mean attaching the tree $R$ below two or one unary 1-vertices.
* K uses $1011$, $11101$, $11(v,11)$, then $11(v,o^k)$ for $k=3,2,1,0$.
* L uses $1110$, $11011$, $11(v,o)$, $1101$, $11(z,11,11)$, $11(z,11,o)$, $11(z,11)$.

The first J list starts with three zeros and thereafter uses two. The second term needs a pure two-vertex arm beside both zeros. The rest decrease first in the number of long markers and then in spare leaves. In the second J list the first four terms require at least three arms at a common parent, impossible in the remaining three terms. These last three require a ternary fork below a zero, absent from the binary packages, and decrease first in zero count then in zero depth. For K, the first term needs two vertices below its zero, the second needs three ancestors of the zero, and the remaining terms have two ancestors and progressively smaller side forests. For L, the first four terms similarly decrease in zero depth, tail length, and extra branches. The last three have terminal zero and decreasing side forests. Every listed term contains one of the patterns excluded in its case.

From turn 11 on, use a 0-root with a single 1-child having three pure 1-chain arms of positive sizes $a\le b\le c$. These trees cannot admit any preliminary term because each preliminary term needs a 1 above a zero. They cannot enter any package code since below each zero the branching degree is at most two. Two such trees compare precisely by componentwise increase of the three sorted arm sizes.

Run $a=3,2,1$ in descending order. At entry turn $t$ for each $a$ run $b$ downward from $\lfloor(t-2-a)/2\rfloor$ to $a$. At each new pair $(a,b)$ starting on turn $s$ run $c$ downward from $s-2-a-b$ to $b$. Each triple fits its turn and the sequence strictly decreases lexicographically. A block ends at next turn $2s-1-a-2b$. Starting at 11 the three successive next turns after the $a$ blocks are 12, 27 and 12288. Thus there is more than enough room for the first replay block at cost at most $256\cdot 5+255$, and the allowable turn then grows by 256 per original move.

This completes the package cases. Together with the chain construction, every longest E play yields a strictly longer D play. Applying [WOpening.md](WOpening.md) gives the stated reduction.
