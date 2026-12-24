# How every longest TREE(3) game begins

**The first three moves are forced, up to the names of the colours and the numbering of vertices. Two shapes remain possible on the fourth turn.** [Both fourth moves win](Nine.md). The exact length is unknown.

**Both fourth-move candidates must eventually appear.** In fact [MustPlay.three](TreeThree/MustPlay.lean) proves that every optimum uses all [15 four-vertex shapes in the restricted game](TreeThree/DFour.lean) on turns 4 through $W-1$. Thirteen are too costly to play first. The distinction is about timing.

Here is the argument. Suppose $X$ is an affordable legal choice right now. If no later tree including the current one embeds into $X$, append $X$ at the end to improve the play. Otherwise take the first tree $Y$ in the remaining play that embeds into $X$. We can insert $X$ just before $Y$ unless $X$ also embeds into $Y$. No earlier tree forbids the insertion, and if $X$ entered a later tree, $Y$ would enter it too. This would contradict legality. Thus in an optimum the two trees must embed into one another. The argument applies within an optimal colour block by [MustPlay.chronological](TreeThree/MustPlay.lean), using the [insertion theorem](TreeThree/Insertion.lean).

Read each tree from top to bottom. The same colour names apply to the entire play.

```text
  1            2            3                4, choice F       4, choice L

  Red          Blue         Blue             Blue              Blue
               |           /    \            |                 |
               Blue      Green  Green        Green             Green
                                            /     \            |
                                          Green  Green         Green
                                                               |
                                                               Green
```

In [the formal statement](TreeThree/Forced.lean), a move and its pictured tree must embed into each other. With finite trees this means the same labelled shape. The statement quantifies over **all** optimal lists in the meet-tree model. [FriedmanOrderBridge](src/FriedmanOrderBridge.lean) identifies the maximum in this model with the order formulation.

A fourth move has a permanent effect on all subsequent trees. The blue edge forbids one blue vertex below another. The fork on turn three gives each blue vertex at most one child. If it has a child, the whole subtree below it is green. After F that green subtree must be a path. After L it must be a star, allowing zero or one leaf as well. The green part above the blue vertices can still branch without a fixed bound.

## Why the opening is forced

One can prove that a particular opening achieves the optimum while still missing other, tied openings. The [previous result](Single.md) was of this form. Three further steps rule out alternative shapes.

1. **A colour change is permanent.** Call a tree pure when all its vertices have one colour. After removing the singleton's colour, rename the remaining colours so green first appears on its own later than blue does. Write $W$ for two plus the maximum length from turn 2 subject to every tree containing blue. In every optimum the first all-green tree occurs exactly on turn $W$, uses $W$ vertices, and starts a purely green suffix. The preceding block therefore attains the blue-containing maximum.
2. **The blue-containing block has only one optimal first pair.** [DUnique.canonical](TreeThree/DUnique.lean) combines the strict length comparisons for all the full-sized representatives. If a smaller actual tree fits a proper representative that preserves the continuation, one can insert the larger representative and retain the original, producing a longer game. [DUnique.prefix](TreeThree/DUnique.lean) handles the two positions and recovers the actual trees up to isomorphism.
3. **Thirteen of fifteen fourth moves lose.** [The menu](TreeThree/DFour.lean) covers all fourth moves by enlargement. [DFourStrict](TreeThree/DFourStrict.lean) excludes shorter moves. For each of the 13 eliminated full-sized choices $X$, let $r(X)$ count the longest continuation from turn 5 still requiring blue. Lean verifies

$$
r(F)\ \ge\ 126+22r(X).
$$

This compares continuations of the restricted game. The permanent transition from step 1 is what makes the restriction decisive for *every* full optimum. The factor 22 does not compare the total lengths of two unrestricted games.

## Why the colour change is permanent

This step works for every number of colours $q\ge3$. The clock $W$ in [Blocks.all](TreeThree/Blocks.lean) is then $W(q-3)$. The distinguished colour is the last surviving colour to appear on its own. Before its first pure tree, every term contains some other colour. The imported [global length identity](src/MultiGlobal.lean) already gives the sum of the two optimal lengths. See [Barstein, Theorem 5.4](https://hexagonmath.org/pdf/2612.03285v1#page=10). Equality of lengths alone leaves room for interleaving.

Suppose the first pure tree of the distinguished colour occurs on turn $j$.

* If $2j\le W$, the [replay estimate](TreeThree/Oriented.lean) gives a **strict** shortfall. The one-colour suffix has enough room to simulate the remaining moves and still beat the original play. Hence $2j>W$.
* If a later tree of size at least $j$ contains another colour, repeatedly prune it while keeping a vertex of that colour. The first $j$ descending sizes fit after the prefix. [MultiGlobal.doubling](src/MultiGlobal.lean) gives $2j\le W$, a contradiction.
* Thus all such later trees can be moved before the pure trees while retaining the order within each group. Neither group can exceed its separate maximum. Their sum is optimal, so each attains its own maximum. The original first pure tree is still first in the pure group.
* At the new starting turn $W$ that tree must use all $W$ vertices. Otherwise [Plant.full](TreeThree/Plant.lean) puts one new vertex above its root and inserts this larger tree before the original. Any embedding of the larger tree into a later tree would give an embedding of the original. The extra move contradicts optimality.

The original allowance gives $W\le j$. The preceding block gives $j\le W$. So $j=W$, and no later outsider is possible. This argument concerns the switch to a pure colour. Further phase separations need their own proofs.

## What happened to the thirteen alternatives

The [preliminary sequence](TreeThree/DPrelude.lean) occupies turns 5 through 130 after F. Each of its trees contains L, so it cannot enter any subsequent tree avoiding both F and L. Three different encodings handle the alternatives.

| Excluded fourth moves | How the encoding protects the original data | Lean proof |
|---|---|---|
| One short path case | A marker distinguishes the data branch and a unary path pays for the different copy sizes. | [DShort](TreeThree/DShort.lean) |
| Nine cases imposing a common parent for marks within each branch | Give each child a separate record, distinguishing an unmarked branch, a direct mark and a branch containing a cluster. | [DSibPlan](TreeThree/DSibPlan.lean), [DSib](TreeThree/DSib.lean) |
| Three stars | At most two branches per vertex contain marks. Fill a fixed number of marked positions, leaving the unmarked branches unchanged. | [DBinReflect](TreeThree/DBinReflect.lean), [DBin](TreeThree/DBin.lean) |

The first block of 22 copies fits since $22\cdot5+21=131$. Later blocks get 22 more turns per source step. The codes reflect embeddings and produce increasing sizes, so taking the copies in decreasing order keeps them legal. [DTransfer](TreeThree/DTransfer.lean) and [DTwo.gap](TreeThree/DTwo.lean) assemble the inequalities. The [earlier draft](AfterD.md) and its finite tests are preserved. Some of its codes differ from the formal constructions.

## What is left to calculate

For $X=F,L$, let $a(X)$ count the longest unrestricted two-colour continuation from turn 5 after the indicated four moves. [DTwo.tree and DTwo.colour](TreeThree/DTwo.lean) give

$$
\mathrm{TREE}(3)=4+\max(a(F),a(L)),\qquad
W=5+\max(r(F),r(L)).
$$

[The fifth move](Fifth.md) is now forced for each candidate, giving a reduction to turn 6 and a tower-sized lower estimate on the waiting time for the other fourth move. The four continuation lengths are unknown. [The tie theorem](TreeThree/TwinFinal.lean) removes the choice between rows. The common length still needs an evaluation.

**A common upper bound.** Within either family the size of the green subtree carried by a blue vertex determines how it compares with other such subtrees. [PayloadOrder.reflect](TreeThree/PayloadOrder.lean) proves this for both paths and stars. Replace each blue vertex and its descendants by a terminal labelled by the number of removed green vertices. Keep every other green vertex. A terminal label $k$ costs $k$ in addition to its vertex, so [the code](TreeThree/PayloadCode.lean) preserves the size. A match of codes lifts to a real embedding. The converse can fail when an independent green branch would enter a removed subtree. Thus the coded game can last longer.

Writing $B$ for [Trim.bound](TreeThree/TrimBound.lean) and $C$ for the code `tree unit [bag unit]`, [PayloadBound.cap](TreeThree/PayloadBound.lean) gives $\mathrm{TREE}(3)+1\le B(C,5)$. Taking the smaller of this and the previous ceiling and applying the endgame inverse gives [PayloadBound.bounds](TreeThree/PayloadBound.lean). The resulting interval is contained in the previous interval. Strict improvement of its upper endpoint is open.

**A failed shortcut.** Equal numbers of allowed trees at each size do not let us exchange paths and stars freely. [The adjacent-size counts](Payload.md) rule out even a size-nonincreasing map reflecting all comparisons between these two full families. An exchange proof needs additional restrictions on the plays it compares.
