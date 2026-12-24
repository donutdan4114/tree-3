# The forced tenth move in TREE(3)

**Take the pattern passed over on turn four. Put one copy and five green leaves under a green root.** Every longest game has this tenth tree after a consistent renaming of colours and vertices. The two choices on turn four both attain the maximum, so the two rows below exhaust the optimal openings through turn ten.

![Both openings. The last column has one blue-rooted pattern beside five green leaves.](paper/ten.svg)

[**TenOpening.optimal**](TreeThree/TenFinal.lean) starts with an arbitrary legal play of length TREE(3). The theorem includes the singleton, the colour maps, the eight moves from turn two through turn nine, and the tenth tree. [Twin.realized](TreeThree/TwinFinal.lean) supplies an attaining play for each of the two [earlier openings](Nine.md). The picture is generated from actual trees and [checked for sizes and non-embedding](tools/draw_ten.py).

## Why the tenth move is forced

Call the four-vertex pattern omitted on turn four $z$. A tree is marked if it contains $z$ as an embedded tree. In a longest game the marked trees after turn nine occur together, before the unmarked blue-containing trees. This is the [earlier separation](Nine.md). We now have an internal order for the marked trees.

Count the **other** branches under the green root, excluding the copy of $z$. Call each of them a side. The following three parts are consecutive and nonempty, and each is optimal at its own starting allowance.

| Part | Allowed trees | What the proof uses |
| --- | --- | --- |
| Wide | At least three sides, all green | The sides form a forest ordered by injective matching. |
| Double | Two sides | At least one is all green. The other may contain blue, subject to the earlier exclusions. |
| Simple | One side, then none | One free side at a time, followed by a green parent above $z$, then $z$ alone. |

[MarkedNext.phases](TreeThree/MarkedNextWide.lean) proves this order and full use of the first allowance in each part. [TenOpening.three](TreeThree/TenOpening.lean) places those parts in the original game. [SimplePhase.optimal and realize](TreeThree/SimplePhaseOptimal.lean) prove the precise two-tree ending and the correspondence of optimal one-side lists in both directions.

### Why interleaving loses

A smaller width can make some larger widths impossible, so merely sorting a legal list would be unsound. The two separations use the same principle. Look at the first move of the later class. If every subsequent earlier-class tree already fits at that turn, a move can be brought forward. The displaced move gains one vertex of allowance. Extending it by one vertex and retaining the original would then improve the play.

The difficult case is a later tree that was too large at the cut. In that case one can prune the large tree to produce a legal sequence of smaller trees and recode the rest of the play. The recoding must reflect embeddings, so that any forbidden comparison in the new list would give one in the old list. Its additional vertex cost has to be covered at every turn.

* The [first exchange](TreeThree/MarkedNextExchange.lean) puts moves with at least two sides before the simple moves. It uses a [coding inside one side](TreeThree/MarkedNextCode.lean).
* The [second exchange](TreeThree/MarkedNextMiddle.lean) puts wide moves before pairs. It [stores green forests or mixed pairs in two sides](TreeThree/MarkedNextDuo.lean). [Six temporary pairs](TreeThree/MarkedNextFund.lean) cover the overhead when the first pair comes at allowance eleven or later. The proof at allowance ten has its own shorter argument.

### Five possibilities and four exclusions

The root and its distinguished branch cost five vertices. Since the first wide tree spends ten vertices, the remaining green forest costs exactly five. [GreenForests.compare](TreeThree/GreenForests.lean) proves that one such marked tree embeds in another exactly when the sides of the first can be assigned to distinct sides of the second with an embedding on each assigned pair.

| Side sizes | Shapes | Why this can or cannot start an optimum |
| --- | ---: | --- |
| $3,1,1$ | 2 | The three-vertex tree is a fork or path. It must be absent from every later side. That makes it available as a marker for [packing a whole later forest into one side](TreeThree/TenthTall.lean). |
| $2,2,1$ | 1 | Every later forest can have at most one side larger than a leaf. [Encode it with a fork](TreeThree/TenthEdges.lean) and use a path to remember how many leaves remain. |
| $2,1,1,1$ | 1 | All later forests of width at least four consist only of leaves. Their width fits into a path, while [triples get a separate encoding](TreeThree/TenthFourBase.lean). |
| $1,1,1,1,1$ | 1 | The only survivor. Every remaining forest in this part has three or four sides. |

The first two rows turn the entire suffix into triples. [Ten preliminary forests](TreeThree/TenthWarm.lean) of width at least four can safely precede those triples. This replaces one move by ten and pays for up to nine extra vertices of encoding per later move. In the third row, [three preliminary forests](TreeThree/TenthFour.lean) replace one move and pay for up to two extra vertices. Either improvement would contradict maximality. [Tenth.first](TreeThree/Tenth.lean) combines the exclusions.

The independent [finite check](tools/tenth.py) finds 140 marked trees of size at most ten in each row. Exactly 88 use all ten vertices, of which five are wide. The count illustrates the reduction. The Lean proof rules out the other choices without assuming those counts.

## What remains to evaluate

Delete the tenth move. The next wide forest has an allowance of **six vertices in total**. From here the forest game has only two widths. Let $f$ be the maximum number of successive forests with three or four all-green trees, starting at total size at most six, increasing the allowance by one per turn. Earlier forests must never match into later ones. [GreenForests.residual](TreeThree/TenFinal.lean) proves both attainment and the upper property of this maximum. The opening row has disappeared from this part of the calculation.

Let $b(t)$ count the maximum number of double moves at allowance $t$, with the opening restrictions retained. [TenOpening.doubleTie](TreeThree/TenOpening.lean) proves equality between rows at the required allowance. Let $a(t)$ count the maximum number of unmarked blue-containing moves in the common [Safe game](TreeThree/DGoal.lean). Let $p(t)$ count the maximum number of all-green moves from allowance $t$, so $p(t)=w(t-1)$ for positive $t$.

Write $F(t)=t+a(t)+p(t+a(t))$. This returns the next available turn after running the two games. The same function occurs **twice** in the remaining calculation.

$$
x=6+f+b(11+f),\qquad \mathrm{TREE}(3)=F\big(F(x)+7\big)-1.
$$

[**GreenForests.formula**](TreeThree/TenFinal.lean) is the formal statement. The shift is easy to check.

1. The wide and double parts end at allowance $11+f+b(11+f)$. Removing the green root and the four-vertex tag leaves $x$ vertices for the free side.
2. The [free-side game](TreeThree/OpenFormula.lean) splits into the common game and the all-green game, and finishes at $F(x)$. Restore the five vertices and spend the two forced closing moves. The ordinary unmarked part starts at $F(x)+7$.
3. Run the same two games again. Subtract one to convert the first unused turn into the total number of moves.

This identity still contains game maxima. It does not evaluate TREE(3).

## Next test

The full-size forests of cost six consist of seven triples and three quadruples. This is a [finite enumeration](tools/tenth.py). [The next checkpoint](Eleven.md) proves both ideas work and forces the two-edge quadruple. The original proposals are preserved here.

* **Early triples.** Store the three initial trees under a new green root. At most two later sides can contain that entire pattern, since three such sides would accept a matching of the initial triple. Try keeping two slots for these exceptional sides and storing the rest below a single marker. A proof needs to reflect comparisons in every direction and pay the vertex overhead before playing any recoded term.
* **Quadruples with one three-vertex side.** Until the first triple, the next quadruples would have to avoid the three-vertex side in every position. Avoiding the fork leaves paths. Avoiding the path leaves stars. Try bounding this initial stretch by sorted quadruples of side sizes. The other full-size quadruple consists of two edges and two leaves. It admits the [long construction used in the lower bound](TreeThree/WidthBoostPlay.lean). A legal construction alone does not imply that its first quadruple is forced.
