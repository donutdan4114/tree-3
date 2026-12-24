# The fourth choice determines the eighth tree

**Every longest game follows one of the two rows below through turn eight**, after renaming colours and ignoring vertex numbering. On turn nine it uses exactly nine vertices and contains the four-vertex pattern omitted on turn four. [EightFinal.three](TreeThree/EightFinal.lean) and [NineTime.three](TreeThree/NineTime.lean) are the statements for actual optimal plays of Friedman's uppercase game. The subsequent [ninth-move and tie proof](Nine.md) shows that both rows attain TREE(3).

![Two possible openings with the newly forced eighth trees highlighted.](paper/eight.svg)

## Reading the trees

$B$ and $G$ are blue and green leaves. Write $G(X,Y)$ for a green root with children $X,Y$, and consecutive letters for a path. Let $F=B(G(G,G))$ and $L=BGGG$. Denote the **unused** one by $z$. The first three trees are a red singleton, a blue edge and $B(G,G)$.

| Turn 4 | Turn 5 | Turn 6 | Turn 7 | Turn 8 |
|---|---|---|---|---|
| $F$ | $BGGGG$ | $G(G(L))$ | $G(L,B,B)$ | $G(L,B,G,G)$ |
| $L$ | $B(G(G,G,G))$ | $G(G(F))$ | $G(F,B,B)$ | $G(F,B,G,G)$ |

The [previous proof](Seven.md) supplies turns one through seven. The [diagram generator](tools/draw_eight.py) draws the two rows and checks their legality with the finite matcher. Lean formulates the shape comparisons by embeddings both ways, so the proof allows arbitrary vertex numberings.

## Eliminating alternatives

First restrict the remaining game to trees containing blue. Call a tree marked if it contains $z$. [EightTime.marked](TreeThree/EightTime.lean) uses the earlier delay theorem to force a marked eighth move. A marked tree is either $z$ itself or has a green root with a copy of $z$ as a direct child. The [sixth move](SixClass.md) prevents a deeper occurrence under two green ancestors. The seventh move permits at most one additional child containing blue. Call the other children besides the distinguished $z$ the side branches.

A seven-vertex eighth tree could trade places with the seventh. The two are incomparable because the seventh cannot enter the eighth and an embedding at equal size is reversible. The swap would contradict the forced seventh tree. [EightCover.cover](TreeThree/EightCover.lean) handles smaller trees and partitions the remaining possibilities, including trees that embed in a single-branch alternative. If $T$ embeds in a move $S$, every continuation after $T$ also avoids $S$. This lets an exclusion for $S$ cover such $T$.

[Eight.eighth](TreeThree/Eighth.lean) and [Eight.valid and distinct](TreeThree/EightValid.lean) give six mutually distinct, legal candidates after the first cuts. All have eight vertices. The table gives the **minimum loss in the blue-containing block** against the winning choice of eighth tree in the same row. A comma separates side branches.

| Side branches beside $z$ | Loss | Argument |
|---|---:|---|
| $B,G,G$ | 0 | [Unique survivor](TreeThree/EightFinal.lean) |
| $G,G,G$ | at least 1 | [Recolour one leaf](TreeThree/EightGreen.lean) |
| $B,GG$ | at least 1 | [Encode multiplicity by a path](TreeThree/EightChain.lean) |
| $GG,G$ | at least 4 | [Five preliminary moves](TreeThree/EightFour.lean) |
| $BG,G$ | at least 4 | Same |
| $GB,G$ | at least 4 | Same |

A replay turns every legal old suffix into a legal new suffix. It must fit the new size limits, avoid the new prefix and **reflect embeddings**. If the image of $X$ enters the image of $Y$, then $X$ must enter $Y$. This last implication prevents the replay from creating a forbidden pair. Each comparison below allows arbitrary interleaving of marked and unmarked trees.

### The cut before the table

An eighth move with one side $K$ of size three loses at least six moves. Replace turns 5–8 by the [ten preliminary moves](TreeThree/T5WideFront.lean) through turn 14. Replaying turn 9 at turn 15 gives six extra vertices per tree.

In a marked frame, collect the pure green sides in a forest $A$ and encode the possible extra blue side with a tree $S$. Use a blue leaf for absence, $G(B,X)$ for an ordinary blue-containing side $X$, and $G(K)$ or $G(K,B)$ for a second $z$, according as $K$ contains blue or does not. The image is $G(z,G(K,S,A))$ where $A$ supplies zero or more children. Map bare $z$ to $G(z,K)$ and unmarked $X$ to $G(B,B,B,X)$. See the [side code](TreeThree/EightSlot.lean), [frame](TreeThree/EightFrame.lean), [mixed comparisons](TreeThree/EightOrder.lean) and [six-turn gain](TreeThree/EightReplay.lean). The inequality in Eight.margin includes the replaced eighth move on the right.

### The two one-turn gains

For three green leaves, play the winning eighth tree and then $G(z,G,G,G,G)$. In the old suffix, three sides can only be a bare blue leaf and two pure green arms. Recolour the blue leaf green. If a shorter source uses that new green leaf, it can use an unused pure arm instead. For two such three-side codes cancel the common leaf. Wrap unmarked $X$ in $G(X)$ and keep the remaining trees unchanged. [EightGreenCore](TreeThree/EightGreenCore.lean) proves reflection.

For $B,GG$, play the winning eighth tree and then $G(z,B,G(G,G))$. In the old suffix a blue-containing side can have only green leaves as companions. Replace $m$ such leaves by a single green path on $m$ vertices, omitting it when $m=0$. For pure forests with at least two sides, add a leaf. For a single pure side, add the leaf **inside** that side at its root. This protects comparisons against the new path because a path can receive the enlarged side only when the original side was a singleton. [EightChainSingle](TreeThree/EightChainSingle.lean) proves that fact. [EightChainOrder](TreeThree/EightChainOrder.lean) checks the crossings among the cases.

### The common four-turn gain

For each of the last three rows replace turn eight by [five moves](TreeThree/EightPrefix.lean) with side forests

$$
(B,GG),\quad (B,G,G,G),\quad (GB,G,G),\quad (BG,G,G),\quad (B,G,G).
$$

Now replay turn 9 at turn 13. Keep $z$, $G(z)$ and $G(z,z)$ as special cases. Protect an ordinary single side $X$ with $G(BGG,X)$. Encode multiple sides in a single blue-containing branch $H$ with an extra green leaf beside it. Under the $GB,G$ prohibition the optional blue side is determined up to equivalence by its size. Use a green root over one more blue leaf than that size, with size zero for absence. Place that tree beside the pure sides under a green root to form $H$. Under the other two prohibitions put a $BG$ marker beside the old sides under the root of $H$. The old sides avoid $BGG$ and $G(BG)$ in these cases.

[EightMulti](TreeThree/EightMulti.lean) proves coverage, [EightMultiOrder](TreeThree/EightMultiOrder.lean) reflects comparisons of these branches, and [EightFourOrder](TreeThree/EightFourOrder.lean) handles all pairs of cases. Since all five moves are available in the original row, [EightFour.margin](TreeThree/EightFour.lean) yields the four-turn gain before the proof has identified the survivor.

## How far apart can whole games finish?

Let $N_F,N_L$ be the best **total lengths** after the two displayed eight-turn histories. [EightFinal.tree, compare and realized](TreeThree/EightFinal.lean) show that $\mathrm{TREE}(3)=\max(N_F,N_L)$ and that winners and ties agree between the blue and unrestricted games. Each number includes the first eight turns. Each still requires an unknown maximum from turn nine.

Write $K$ for a power tower of 65,538 twos. Let $D(x)$ apply the tower rule $R_0$ from [the lower-bound guide](Pure.md) exactly $x$ times starting at $x$. [EightLoss.separation](TreeThree/EightLoss.lean) gives

$$
N_F=N_L\quad\text{or}\quad D^{[K]}(N_F)<N_L
\quad\text{or}\quad D^{[K]}(N_L)<N_F.
$$

The [later theorem](TreeThree/TwinFinal.lean) selects the equality case for these two rows. The separation argument still gives a quantitative interpretation of every loss in the table. For a losing candidate with best total $S$, row winner with total $T$ and listed margin $j$, [EightLoss.margin](TreeThree/EightLoss.lean) proves $D^{[Kj]}(S)<T$.

To see why, let $s$ be the first unused turn after the longest blue-containing block. All six candidates leave enough legal blue trees to ensure $s\ge2^{999}$ by [EightFund.capital](TreeThree/EightFund.lean). [EightLoss.factor](TreeThree/EightLoss.lean) gives the full optimum for that prefix as $H(s)=s+w(s-1)-1$. [PureJump.jump](TreeThree/PureJump.lean) proves $D^{[K]}(H(s))<H(s+1)$ throughout this range. The proof separates nonbinary from binary play. One extra vertex at the nonbinary start buys at least $4K$ vertices at the binary start. The first four allow a replay of the previous binary game entirely inside the noncomb block. Each subsequent four pay for another comb endgame by [CapPeel.step](TreeThree/CapPeel.lean). This is a comparison at the ordinary budgets of both rows. The [earlier shift theorem](OpeningShift.md) changed the starting budget after turn seven.

## The ninth turn

[Lean proves](TreeThree/NineTime.lean) that the tree is marked and has exactly nine vertices. A strict legal enlargement within budget could be inserted just before the proposed tree, yielding a longer play. For marked trees the proof constructs such an enlargement whenever room remains. Beside a blue-containing side, at most one pure side is possible since turn eight forbids two. A pure companion can gain a green ancestor. A lone blue side or a pure forest can gain a green leaf. Bare $z$ can gain a green root.

**Separate finite tests.** [The enumeration](tools/ninth.py) finds the same counts in each row, up to isomorphism.

| Requirement | Legal on turn 9 | Of size 9 |
|---|---:|---:|
| Any permitted tree | 8,208 | 5,757 |
| Contains blue | 7,722 | 5,471 |
| Contains $z$ | 53 | 32 |

Among the 32 marked shapes, the counts for one, two, three and four sides are 18, 12, 1 and 1 respectively.

* A fixed map of individual trees preserving all legal one- and two-move histories fails in both directions. In the marked pool the counts with at least ten embedding targets are 12 and 13. At twelve targets they reverse to 10 and 9. The [argument using equal pool sizes](OpeningShift.md#a-fixed-substitution-cannot-do-this-at-the-real-allowance) applies again.
* Even allowing a different order of play does not always repair swapping $z$. [A restricted example](tools/complex_ninth.py) selects marked trees with at least two sides and sizes at most ten. The chosen sets admit 49 or 47 moves depending on the row. After exchanging tags every affordable first move would rule out another selected tree of size ten. This says nothing about the winning row.
* [A proposed replay](tools/ninth_replay.py) targets 17 single-side choices and seven choices of the form $G(z,A,G)$ with $A$ of size three. It replaces the ninth tree by ten moves and has passed finite comparisons on marked trees through size ten and unmarked blue trees through size five. The ten-tree test remains finite. A [twelve-tree replacement](TreeThree/NineReplay.lean) now proves all 24 exclusions, and [three more comparisons](Nine.md) exclude seven more. The only survivor is $G(z,z)$.

Run the scripts with [the research checks](tools/check_research.py). They are outside the Lean proof.
