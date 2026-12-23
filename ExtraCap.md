# A strictly smaller upper bound for TREE(3)

> The [next refinement](Inversion.md) reuses this spare turn and supersedes the upper endpoint below.

Let $B$ be the previous [turn-six upper endpoint](TreeThree/FourInterval.lean) for the start of the comb phase. Set $c_0=1$ and $c_{j+1}=1+\operatorname{close}(c_j)$, where [close](TreeThree/Cascade.lean) gives the first unused turn after playing all initially affordable comb layers in descending order. The new bound subtracts $c_7$ from $B$ **before** applying the endgame score function $S$.

$$
\operatorname{TREE}(3) \le S(B-c_7) < S(B-1) < S(B).
$$

[ExtraCap.refinedBounds](TreeThree/ExtraCapGain.lean) and [ExtraCap.bounds](TreeThree/ExtraCapBound.lean) prove these inequalities in Lean. The reduction applies to the numerical upper bound. The exact value and the distance from the new bound to that value are unknown. The comparison is with the earlier result in this repository.

## Why an extra turn helps

When an upper calculation has room for a move the real game need never play, it can afford larger trees for the entire remaining game. A longer artificial ending fits under the very same ceiling. Inverting the increasing score function then leaves fewer possible values for the start of the real ending.

Write $W$, $v$, and $u$ for the actual starting turns of the one-colour, binary noncomb and comb phases. The proof reserves a term in the upper calculation just before turn $W$. Starting the one-colour suffix at $W+1$ gives an attainable binary starting turn of at least $v+8$, then an attainable comb starting turn of at least $u+c_7$. The new [margin theorem](TreeThree/ExtraCapGain.lean) gives $u+c_7\le B$.

## A common interface for all four upper estimates

[ExtraCapLabels](TreeThree/ExtraCapLabels.lean) shows that each estimate can reach, or dominate, a turn-six calculation with ordinary green nodes and four possible terminal labels. A blue vertex with a green subtree of size $k$ receives a label costing at most $k$, in addition to one unit for the vertex itself. A comparison of labels must imply a comparison of the sizes. The [four-label theorem](TreeThree/FourLabels.lean) ensures $0\le k<4$.

* The turn-six grammar already has four distinct cost-free labels.
* The turn-five grammar can cut at a terminal with four units in its bag and retain representatives for the smaller bags.
* In the turn-four fork grammar, first cut at a terminal carrying a green cherry. Green chains with up to four vertices survive, as does the bare terminal. Cut at the representative of the four-vertex chain next. These artificial choices are valid in the upper calculation regardless of which opening wins the real game.
* [ExtraCapSyntax](TreeThree/ExtraCapSyntax.lean) proves that the turn-one three-colour estimate dominates the turn-three estimate, which dominates the turn-four fork estimate. The proof simulates cuts in expressions enlarged by extra tags and free product coordinates.

Use [Fifth.joint](TreeThree/FifthClocks.lean) to select a winning pair of moves four and five. Take an optimal colour-only history starting on turn six. The green fork with two blue leaves is legal at that point, no matter which pair was chosen. By [MustPlay.initial](TreeThree/MustPlay.lean) that shape occurs up to mutual embedding. [ExtraCapWeighted](TreeThree/ExtraCapWeighted.lean) proves that it yields a branching green root in the encoded list. The first branching green root may occur earlier.

## Verified mechanism

[ExtraCap.jump](TreeThree/ExtraCap.lean) is a sufficient condition at a cut of an expression code. The old move costs at most the current allowance in the applications. Its residual code must admit representatives of all survivors that reflect comparisons and do not increase costs. Suppose an extra term fits on the next turn. If no represented earlier move embeds into it, and it embeds into no represented later move, insert it at that break. The later list in this theorem is allowed to **use the extra turn already**. This matters when trying to replay a longer endgame. A proof that only increases the total length by one would be insufficient.

[ExtraCap.branching](TreeThree/ExtraCapTree.lean) constructs such a term for any code `tree unit [a]` when the current move has a green root and at least two children. List a marked child first. The residual grammar has a slot for zero retained children and a slot for one. The two-vertex green chain can be written in the second slot with a retained green leaf. Its cost is two.

* Every earlier survivor must fail to embed into the two-vertex green chain. A tree containing a terminal satisfies this exclusion when the terminal and green node tags differ.
* For each later survivor require a green root at which the first source child embeds into no child. The encoding can then put every arm in the label of slot zero, leaving no retained child. The reserved slot-one term can neither match this root nor descend into a child.

The proof uses the same comparison-reflecting relation for the reserved term and the represented earlier trees. It makes a special choice of representatives for the later ones. Reflection alone would not force that choice.

[ExtraCap.forest](TreeThree/ExtraCap.lean) handles the corresponding event in a bag of trees. After the first arm matches, Trim retains the entire tree grammar for that successful coordinate. Put an affordable witness into the coordinate such that the first arm cannot enter it, and leave the remaining forest empty. No actual successful match can enter this witness. All later bags with no match of the first arm use the other sum tag.

[ExtraCap.chain](TreeThree/ExtraCapForest.lean) permits arbitrarily many singleton bags before that branching bag. Each singleton cut changes the arm grammar. The proof transports the witness, all remaining arms and all required noncomparisons through every such change. The suffix allowance is again one larger.

[ExtraCap.rootOne](TreeThree/ExtraCapWrap.lean) exposes the bag calculation after an initial green unary cut. The resulting expression retains a sum of the old terminal labels and a unit paired with a bag of residual trees. The other lemmas in this module cover terminal label cuts, one unit of root cost, and a complete sequence of left-side moves before a right-side game.

[ExtraCap.interleave](TreeThree/ExtraCapSum.lean) keeps the original turn order even when terminal labels are interspersed among singleton bags. It takes a sum of terminals on the left and bags of trees on the right. Until the first marked branching bag, each move is either a terminal or a singleton bag whose arm cannot enter the witness or any arm of the final suffix. The same exclusion is required of the first arm of the branching bag. From then until the reserved turn, the only conditions are validity, affordability and the usual forbidden comparisons. The companion lemma `eraseUnit` compares this sum to the unit-paired form given by `rootOne`.

## Chronological transfer

[ExtraCapColour](TreeThree/ExtraCapColour.lean) transports the whole remaining tree after an initial terminal cut. All occurrences of the old labels are replaced with representatives, preserving the green skeleton. [ExtraCapUnary](TreeThree/ExtraCapUnary.lean) removes one unit of cost for the root and maps each survivor to a terminal or a bag of children. The image of a green leaf supplies the cheap witness. [ExtraCapHistory](TreeThree/ExtraCapHistory.lean) handles all possibilities for the first green root and permits reordering siblings before the cut.

[ExtraCapEnd](TreeThree/ExtraCapEnd.lean) gives $S(t)+1=\operatorname{close}(t)$ for $t\ge6$ and transfers one-colour trees into the expression grammar. Together these facts give the first strict improvement, $u+1\le B$.

## Amplification at the two earlier phases

[Gain.moreHigh](TreeThree/ExtraCapGainRoot.lean) starts with an optimal nonbinary block at allowance $t\ge4$. Write $X$ for its first tree. At $t+1$, add these moves before the whole original block.

1. Put a new parent above $X$.
2. Add two leaf children at the root of $X$.
3. Add one child at the root of $X$, replaying a binary game at allowance three in this child. This gives at least five moves.

All these trees properly contain $X$. The first move cannot enter a later enlargement because $X$ cannot enter an old child or a binary child. The two-leaf enlargement also has too many children to match a later enlargement at the root. For the remaining comparisons, a finite injection argument cancels the unchanged children of $X$. These seven extra moves and the initial extra unit advance the endpoint by at least eight.

[Gain.moreLow](TreeThree/ExtraCapGainPair.lean) takes an optimal binary noncomb block with first tree $X$. At allowance $t+k+s$, prepend $k$ blocks. In the first, play a binary root with two children. One child is $X$ with $k-1$ unary ancestors, and the other is a comb drawn from the descending layers at allowance $s$. In the next block decrease the number of ancestors by one. The comb allowance then becomes $1+\operatorname{close}(s)$. A noncomb cannot enter the comb child, so the decreasing number of ancestors excludes all forward comparisons between blocks. Each new tree properly contains $X$ and can precede the original block.

Take $k=7$ and $s=1$. The comb allowances begin $1,3,9$ and the total shift is $c_7$. [ExtraCapGain](TreeThree/ExtraCapGain.lean) applies this stronger ending to all four calculations and proves the final strict comparison.

Build all these modules with `. ./env.sh; LEAN_NUM_THREADS=2 lake build TreeThree.ExtraCapGain`.
