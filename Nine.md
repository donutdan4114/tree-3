# Both openings reach TREE(3)

**There are exactly two optimal openings through turn nine**, up to the names of colours and vertices. Both extend to a longest play. The choice is on turn four. On turn nine the green root carries two copies of the pattern that was passed over.

![Both optimal openings. Turn nine has two paths in the fork row and two forks in the path row.](paper/nine.svg)

[**Nine.three**](TreeThree/Ninth.lean) restricts every longest play to the displayed rows. [**Twin.realized**](TreeThree/TwinFinal.lean) goes the other way. For either row and each initial colour there is a legal completion of length TREE(3), counting the opening. [The drawing program](tools/draw_nine.py) checks sizes and legality. The proof of optimality is in Lean.

## The ninth tree

Write $B$ and $G$ for blue and green leaves, $G(X,Y)$ for a green root with children $X,Y$, and consecutive letters for a path. Let $F=B(G(G,G))$ and $L=BGGG$. Write $z$ for whichever of $F,L$ was **unused** on turn four. The previous result [forces turns five through eight](Eight.md). We work first with the longest continuation in which each tree must contain blue. [The earlier phase theorem](Phases.md) connects this to the full game.

A tree is **marked** if it contains $z$. By turns six and seven it is $z$ itself or has the form $G(z,A_1,\ldots,A_m)$. We call the $A_i$ its sides. At most one side contains blue. Turn eight limits any blue-containing side to at most one companion. A **clean** side avoids both four-vertex patterns and both trees from turns two and three. The only possible side containing $z$ is another copy of $z$. Embeddings may move the root, so a comparison proof must check embeddings into a single branch as well as those matching the two roots.

[NineTime.first](TreeThree/NineTime.lean) forces a marked ninth tree with nine vertices. Its sides therefore contain exactly four vertices in total. Here is the full breakdown for either row.

| Sides besides the distinguished $z$ | Shapes | Minimum blue-containing moves lost | Proof |
|---|---:|---:|---|
| One clean tree of size four | 17 | 11 | [Nine.skipOne and margin](TreeThree/NineReplay.lean) |
| A clean tree of size three and $G$ | 7 | 11 | [Nine.skip and margin](TreeThree/NineReplay.lean) |
| $B,GGG$ or $B,G(G,G)$ or $BG,GG$ or $GB,GG$ or $GG,GG$ | 5 | 9 | [NineMix.five and margin](TreeThree/NineMixReplay.lean) |
| $GG,G,G$ | 1 | 2 | [NineTriple.improve](TreeThree/NineTriple.lean) |
| $G,G,G,G$ | 1 | 2 | [NineQuad.improve](TreeThree/NineQuad.lean) |
| $z$ | 1 | 0 | [Nine.first](TreeThree/NineGap.lean) |

The counts come from a [finite enumeration](tools/ninth.py). [NineCover.cover](TreeThree/NineCover.lean) and [Nine.gap](TreeThree/NineGap.lean) establish the exhaustive alternatives and the uniform two-move loss independently of the enumeration. The margins compare the best blue-containing continuation in the **same row** with one starting at the listed move. They need not be sharp.

## How the exclusions work

To disqualify a move we replace it by several legal trees, then encode every later tree using the extra budget. If an earlier encoded tree fits in a later one, the same comparison must hold between the originals. This property is called order reflection. It guarantees that the encoded suffix is legal. Separately, the replacement trees must all miss that suffix.

* **Single side or leaf companion.** Test against $G(z,A,G)$ for a clean $A$ of at most four vertices. Even if this test tree is too large to play, a ninth move contained in it forbids it later. Put $M=A$ if $A$ contains blue and $M=G(B,A)$ otherwise. The [twelve preliminary trees](TreeThree/NinePrefix.lean) give eleven extra vertices. A clean single side $X$ becomes $G(G^4(M),X)$, where the exponent adds four green parents. Multiple sides are [packed into one tree](TreeThree/NinePack.lean) beside a green leaf. That tree avoids $G^4(M)$. This separates the single-side code from the multiple-side code. The [comparison proof](TreeThree/NineOrder.lean) includes second tags and interleaved unmarked trees.
* **Five pairs.** All five embed in $G(z,GBG,G(G(G,G)))$. The [ten preliminary trees](TreeThree/NinePurePrefix.lean) use three or more sides. Thereafter represent a pure green forest $A$ by the two sides $G(GGBG,A)$ and $G(G(G,G))$, where $A$ denotes the entire list of children. This costs nine extra vertices. A clean blue-containing side $X$ becomes $G(B,X)$. Its two blue branches cannot fit in the one-blue package. In the reverse direction a match would put $GBG$ inside $X$ and the fixed green side inside its companion, contradicting the test. See [the marking argument](TreeThree/NineMixPack.lean) and [the complete comparison](TreeThree/NineMixOrder.lean).
* **Three sides.** After $GG,G,G$, every remaining forest of at least three sides consists of green leaves. Encode $m$ such leaves by a green path of $m-2$ vertices and two leaves. In shorter forests, add a leaf at the root of each pure side. Only a side that was originally a leaf can then enter the path. [Three preliminary trees](TreeThree/NineTriplePrefix.lean) pay for the [two-vertex increase](TreeThree/NineTripleOrder.lean).
* **Four leaves.** Play $G(z,z)$ instead, then two [pure side forests](TreeThree/NineQuadFront.lean). A former second tag with zero or one companion becomes four pure sides, three of them leaves. A pure triple must therefore keep at least two nonleaf sides. Leave the shortest path in the triple unchanged, if one exists, and put a green parent over each other path. Leave every branching tree unchanged. If a comparison sends the unextended path to an extended one and needs that extra vertex, swap its assignment with the arm sent to the shortest target path. The [exchange proof](TreeThree/NineQuadTriple.lean) checks this for unordered triples.

## Why both rows win

After $G(z,z)$, a marked tree has **exactly one** copy of $z$. When comparing two marked trees, the tag can be cancelled and only the matching of the other sides matters. No side contains the tag. Replacing $L$ by $F$, or vice versa, now preserves the marked game at no cost. The unmarked blue-containing game is the same in both rows, called `DGoal.Safe` in [Lean](TreeThree/DGoal.lean). [TwinRows.outside and inside](TreeThree/TwinRows.lean) prove these facts.

The difficulty is that a blue-containing tree **without** $z$ might precede one **with** $z$. The two separate comparisons would then be insufficient. For example, take $A$ to be the pure three-vertex tree under the other row's tag. The unmarked $G(B,A)$ may precede $G(z,B)$, but swapping the tag lets $A$ enter the new tag and the blue leaf take the spare blue branch. The earlier tree then embeds in the later one. [The finite check](tools/tenth.py) verifies this obstruction in both directions.

Let $P$ be the first unmarked tree, played at allowance $j\ge10$. Suppose a later marked tree has at least $j$ vertices. [Pruning it](src/MarkedPruning.lean) while retaining $z$ gives legal trees of sizes $j,j-1,\ldots,4$. These $j-3$ trees miss all the new unmarked trees below, and no earlier move can enter one without entering the original later tree.

Omit $P$. Starting at allowance $2j-3$, play five trees consisting of $G(P,B)$ with five, four, three, two and one green parents, in that order. The largest has at most $j+7\le2j-3$ vertices. We can now replay the original moves after $P$ with $j+1$ extra vertices each.

| Original | Replacement |
|---|---|
| Unmarked $A$ | $G(P,A)$ |
| $z$ | $G(G(P))$ |
| $G(z,A_1,\ldots,A_m)$ | $G(G(G(P)),A_1,\ldots,A_m)$ |

Every retained side and every later unmarked tree avoids $P$. Hence the new marker cannot move into one of them. The [comparison proof](TreeThree/TwinCodeOrder.lean) and [five preliminary trees](TreeThree/TwinCode.lean) give a strict improvement, contradicting optimality. The [budget proof](TreeThree/TwinExchange.lean) works for every starting allowance at least ten after the same nine exclusions.

All later marked moves therefore fit at the first unmarked turn. The [phase separation theorem](TreeThree/TwinSorted.lean) shows that an optimum must already have all its marked moves first. Otherwise moving the first later marked tree forward would free one vertex for the first unmarked move, which could then be extended by adding a green parent and followed by the old move.

[**Twin.equal, sorted and transport**](TreeThree/TwinFinal.lean) show both rows tie. Any optimal marked block from the other row can be followed by the same optimal unmarked suffix. [**Twin.endpoints**](TreeThree/TwinFinal.lean) carries the tie to all five endpoints including the unrestricted TREE(3) length.

## What remains to evaluate

Let $H$ be the maximum number of marked moves from turn ten. Let $A(t)$ be the maximum length of the unmarked blue-containing game starting with allowance $t$, and $P(t)$ the maximum for a single colour with that allowance. Then [Twin.formula](TreeThree/TwinFinal.lean) gives

$$
s=10+H,\qquad W=s+A(s),\qquad \mathrm{TREE}(3)=W+P(W)-1.
$$

Each maximum still needs an evaluation. The two competing opening histories have disappeared from the calculation. The next structural problem is the marked game alone, where the sides are either entirely green or consist of one clean blue-containing tree with at most one pure companion. No comparison of publication priority follows from these proofs.


## The next finite test

[The turn-ten program](tools/tenth.py) uses the marked classification and checks all 19,600 ordered pairs among 140 affordable marked shapes in each direction. Every marked shape with fewer than ten vertices has a legal enlargement by one vertex within this pool. A longest marked play cannot begin with such a shape because one could insert the enlargement immediately before it. The argument is [formalized for an arbitrary game](TreeThree/NineTime.lean) in `NineTime.maximal`. The enumeration itself is a Python test.

The 88 full-size shapes split by number of sides. There are 51 with one side, 32 with two, three with three, one with four and one with five. They are candidates only. We have not determined which can begin a longest marked game.
