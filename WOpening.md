# Two openings suffice for the first colour endpoint

This is a paper argument extending [Opening.md](Opening.md). It uses the same turn and embedding conventions. It applies to $W$ only, so every tree contains a 0. [OpeningTwo.wPair](TreeThree/OpeningTwo.lean) verifies the displayed result by a partly different route. [OpeningTwo.joint](TreeThree/OpeningTwo.lean) transfers an optimal choice to the full game. The detailed paper constructions below differ in places from the Lean codes. In particular [OpeningGroup](TreeThree/OpeningGroup.lean) proves a gain of five moves for each of F and G into C. The later [one-opening theorem](Single.md) resolves the comparison between these two alternatives.

Write $L(p,q)=P_4(D[p,q])$. Then

$$
W=4+\max\{L(00,0(1,1)), L(01,000)\}.
$$

Here are the nine rows left by [Opening.md](Opening.md), with subscripts naming the corresponding lengths.

| Name | Pair | Comparison |
|---|---|---|
| A | $00,110$ | $L_D\ge23+3L_A$ |
| B | $00,101$ | $L_D\ge2+L_B$ |
| C | $00,1(0,0)$ | $L_B\ge2+L_C$ |
| D | $00,0(1,1)$ | Retained |
| E | $01,000$ | Retained |
| F | $01,110$ | $L_C\ge2+L_F$ |
| G | $10,001$ | $L_C\ge1+L_G$ |
| H | $10,0(0,1)$ | $L_C\ge L_H$ |
| I | $10,0(1,1)$ | $L_B\ge3+L_I$ |

A transfer uses codes for which an embedding between two codes implies an embedding between their originals. We may prepend $s$ preliminary moves if they form a legal sequence starting at turn 4, none embeds in any code, and a code costs at most its original size plus $s$. A uses three codes per original term and has a separate budget check.

## Transfers into C

C consists precisely of trees with a single 0. Comparable zeros give $00$, while incomparable zeros have a 1-meet under avoidance of $00$. Call the unique 0 the mark. An embedding must match marks and preserve and reflect ancestry, since ancestry is determined by meets. All nonmarked vertices are 1.

**G into C.** The root of a G tree is 0 by avoidance of $10$. Every child subtree is monochrome. A 0-child cannot have a 1-descendant because of $001$, and a 1-child cannot have a 0-descendant. Keep the root and the 0-child subtrees, recolouring them 1. Add a new marked child of the root and attach the original 1-child subtrees there. The mark has depth one. It and its parent must match their counterparts, and the two groups of original branches stay separate. Removing the mark in an embedding and reattaching its child branches at the root recovers an original embedding. In particular the new meets between distinct branches formerly below the mark are the roots on both sides. Play $110$ first. It requires mark depth at least two and supplies the extra turn.

**F into C.** Each F tree is either pure 0 or a 1-root with a nonempty family of pure 0-child subtrees and possibly some pure 1-child subtrees. This follows from avoiding $01$ and $110$.

For a pure tree mark its original root, add two unary ancestors above the mark and colour all other vertices 1. An embedding restricts to a root-matching embedding of the originals. For a mixed tree keep the 1-root, give it a new marked child, and move the original 0-child subtrees under that child, recolouring them 1. Retain the original 1-child subtrees at the root and add an extra 1-leaf there. Mixed codes have a vertex incomparable with the mark and the mark has depth one. Pure codes have no vertex incomparable with the mark and its depth is two. Thus there is no cross-comparison. Within mixed codes the roots and marks match. If an original 1-child maps into the extra leaf, it is a leaf itself. Swap its image with the image of the source extra leaf, which lies in another root branch outside the mark. Discard the extra leaves and undo the regrouping as for G.

Play $1110$ on turn 4 and $1(1(0,1),1)$ on turn 5. The second tree has mark depth two and an incomparable 1. The first requires mark depth three. The preliminary moves are legal and neither can enter a code.

**H into C.** In H every 0 is comparable with every 1. Otherwise their meet would be 0 by avoidance of $10$, giving $0(0,1)$. Consequently in a mixed tree all zeros form a chain above all ones. Mark its last zero. In a pure tree mark any leaf. An embedding between mixed codes recovers the original zeros as the weak ancestors of the mark. A mixed mark has descendants, so it cannot enter a pure mark. A pure source entering a mixed code can have no vertex incomparable with its marked leaf, since the mixed mark has no incomparable vertex. The source is therefore a chain, and all its vertices hit the target's original zeros. Between pure trees the colours are automatic.

## Transfers into B and D

B consists of the 0-rooted trees with all other vertices 1, and the 1-rooted trees with a nonempty collection of 0-leaves and no other zeros. In D the zeros are pairwise incomparable and each has at most one child.

**C into B.** Recolour the whole tree 1 and add two new 0-leaves at the original mark. Their meet recovers the mark, so any embedding restricts to one of the originals after recolouring back. Play $011$ and then $01$ first. Both patterns require a nonterminal zero.

**I into B.** In I the root is 0, and all descendants of any 1 are 1. A mixed tree has exactly one maximal pure 1-component, because two such components would give $0(1,1)$. Recolour everything 1 and add two new 0-leaves at the root of that component. For a pure 0 tree instead add three new 0-leaves at the root after the same recolouring. Embeddings between mixed codes match the original component roots by taking the meet of the two zeros, recovering the original 1 set as all weak descendants. A pure code has too many zeros to enter a mixed code. A mixed code cannot enter a pure code since the meet of its zeros has a strict ancestor and every pair of target zeros meets at the root. Pure codes reflect by restriction. The preliminary moves are $011$, $0(1,1)$ and $01$ in that order. The first two are incomparable and all three require a nonterminal zero.

**B into D.** For the 0-rooted type recolour the root 1 and give it a new child branch $01$. Its only zero has a descendant. For the 1-rooted type add a new 1-root above the whole tree and give the new root one extra 0-leaf. Such codes have at least two zeros, all terminal, precluding either cross-comparison. Between codes of the first type the zero and its parent match, so original roots match, and the other branches must avoid the added branch. Between codes of the second type the original tree has at least two vertices. It cannot enter the dummy leaf and lies entirely in the original target subtree because its image is strictly below the image of the new root. Both constructions cost two extra vertices. Play $01(1,1)$ and $011$ first. The former denotes a 0 whose only child is a 1 with two 1-leaves. It cannot enter the three-vertex second move, and all codes have at most one vertex strictly below any zero.

## A into D with three copies per move

An A tree with a 0-root has only 1s below it. Otherwise its root is 1, all zeros are children of the root, and there is at least one such child. Below every child all remaining vertices are 1.

Each code has a 1-root. Its child branches consist of a 1-centre with special marker branches and possibly some ordinary pure 1 subtrees. A short marker is a single 0-leaf and a long marker is the chain $01$. All zeros have depth two, and each has at most one child.

| Purpose | Short markers | Long markers | Ordinary subtrees at the centre |
|---|---|---|---|
| Original 0-child | 2 | 0 | Original children of that 0 |
| Original 1-child | 0 | 1 | Original children of that 1 |
| Extra branch for the mixed type | 0 | 2 | None |
| Whole 0-rooted tree | 3 | 0 | Original children of its root |
| Dummy branch | 1 | 0 | None |

For the 1-rooted type use one branch for each original child and one extra branch for the mixed type. For the 0-rooted type use only the whole-tree branch. In either case add $d$ dummy branches, with $d=4,3,2$ in the three successive copies.

**Reflection.** Every zero lies at depth two in both source and target, so its two strict ancestors must be sent to the two strict ancestors of its image. Thus roots match and centres inject into centres. Every short marker needs a marker, every long marker needs a long marker, and two distinct markers need distinct target markers. The whole-tree branch can only hit a whole-tree branch, and the mixed extra branch can only hit another mixed extra branch. Thus the two types never compare. In mixed-to-mixed embeddings the extra branch consumes its unique counterpart. Among other targets the two-short and one-long signatures can only hit their own kind, never a dummy. All target markers at a matched genuine centre are occupied, so ordinary subtrees can only enter ordinary subtrees. Removing auxiliary vertices and restoring colours gives an original embedding, for the 0-rooted type by restricting to its whole-tree branch. Within a block of three copies the sizes strictly decrease, preventing forward embeddings.

**Initial moves.** For $k\ge a$ let $R(k,a)$ have a 1-root with a single 1-child bearing $k$ markers, $a$ of them long. Its size is $2+k+a$. Play this list from turn 4.

| Turns | Moves in order |
|---|---|
| 4–7 | $01(1,1)$, $01111$, $0111$, $011$ |
| 8 | $1110$ |
| 9 | $R(7,0)$ |
| 10–12 | $R(6,a)$ for $a=2,1,0$ |
| 13–18 | $R(5,a)$ for $a=5,4,\dots,0$ |
| 19–23 | $R(4,a)$ for $a=4,3,\dots,0$ |
| 24–26 | $R(3,a)$ for $a=3,2,1$ |

The first four terms require at least two vertices below a zero, and the fifth requires at least three strict ancestors of a zero. They do not enter later terms or codes. Among the $R$ terms depth forces the centres to match, hence both $k$ and $a$ would have to weakly increase in any embedding. Our order precludes this. No code centre admits four markers, nor three markers including a long one. Each term fits its listed turn.

**Budget.** If the original mixed tree has $n$ vertices and $c$ children at its root, the code size is $n+2c+5+2d\le3n+11$. For the 0-rooted type it is $n+1+3+2d\le3n+11$. The first copy of original move $i$ (zero based) begins on turn $27+3i$, which exceeds $3(4+i)+11$. This proves the transfer and the two-row formula.

## Why simple recolouring is insufficient

There is a short counterexample to transforming A into F by recolouring strict descendants of zeros 0. Take a 1-root with only a 0-child bearing two 1-leaves. In the target, insert a unary 1 between that 0 and the two leaves, so the branching vertex is now 1. The original 0 branching point cannot map to a 0 branching point. After recolouring, both branching points are 0 and the comparison becomes possible. The depth-two markers in the A-to-D construction prevent this displacement.
