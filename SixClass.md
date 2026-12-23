# The sixth move and a comparison from turn seven

**Lean result.** In every longest TREE(3) play, turn six puts two green ancestors above the four-vertex pattern that was *not played* on turn four. This holds in both branches of the [fifth-move theorem](Fifth.md). Only one colour permutation is used throughout a history.

Write $B$ for blue and $G$ for green, with children listed in parentheses. A string denotes a path starting at the root. The [first three trees](Forced.md) are a red singleton, $BB$ and $B(G,G)$. Put $F=B(G(G,G))$ and $L=BGGG$.

| Turn 4 | Turn 5 | Turn 6 | Four-vertex pattern inside turn 6 |
| --- | --- | --- | --- |
| $F$ | $BGGGG$ | $GGBGGG$ | $L$ |
| $L$ | $B(G(G,G,G))$ | $G(G(F))$ | $F$ |

Children are unordered. As in the uppercase game, embeddings preserve colours and lowest common ancestors and may skip the target root. The theorem leaves open which row wins and whether both can occur in longest plays.

## Why the sixth move is forced

Call the pattern in the last column $z$. The [early containment theorem](TreeThree/Fifth.lean) forces the sixth tree to contain $z$ in either optimal colour continuation. The colour game requires every tree to contain blue.

The exclusions from turns two and three imply that a blue vertex has at most one child, with only green descendants. Forbidding $F$ leaves a path under each blue vertex. Forbidding $L$ leaves a green star. In each case turn five forbids the next larger shape, so every blue-rooted subtree enters $z$. This follows from the [order on green subtrees](TreeThree/PayloadOrder.lean).

[SixClass.cover](TreeThree/SixClassCover.lean) puts every eligible marked tree of size at most six below at least one of

$$
G(G(z)),\qquad G(z,B),\qquad G(z,G).
$$

To see this, follow an occurrence of $z$ down from the root. Two green ancestors already use the entire budget. A green root with a second child supplies one of the two side leaves. In either case the resulting six-vertex tree embeds in the proposed move, hence also conversely by equal size. A blue root or a single green ancestor over a blue root fits in $G(G(z))$.

All three choices are available at turn six. By [insertion](TreeThree/MustPlay.lean), each must occur somewhere in a longest continuation up to renumbering. A move below one of them cannot precede it. This forces equality of shapes and rules out undersized candidates. [SixClass.choice and split](TreeThree/SixClassChoice.lean) give this three-way reduction independently of the comparisons between the alternatives.

### The two losing choices

Playing either $G(z,B)$ or $G(z,G)$ prevents $G(z,BG)$ from embedding in any later term. [SixReplay.margin](TreeThree/SixReplay.lean) proves that the best colour history starting with either of these side leaves falls short by at least eight moves. The proof substitutes a [ten-term opening](TreeThree/T5WideFront.lean) from turn five through fourteen, then [encodes the old suffix](TreeThree/SixCode.lean) with at most seven additional vertices per term. Every embedding between encoded trees recovers an old embedding, so legal histories remain legal.

[SixClass.sixth and three](TreeThree/SixClassHistory.lean) combine these comparisons with the three-way reduction. They give the actual opening up to renaming, and an optimal continuation starting at turn seven.

## Which residual length matters?

For a row $i$ in the table let $R_i(A)$ be the greatest number of moves from turn seven that avoid all five earlier two-colour trees, with every new term satisfying $A$. Let $H$ require blue and let $U$ permit all two-colour trees. [SixClass.colour](TreeThree/SixClassHistory.lean) and [SixClass.tree](TreeThree/SixClass.lean) give

$$
W=7+\max_i R_i(H),\qquad
\mathrm{TREE}(3)=6+\max_i R_i(U).
$$

The offset for $W$ counts the first unused turn. TREE(3) counts moves. Both comparisons have the same winners and agree on ties. [SixClass.endpoints and allIff](TreeThree/SixClass.lean) also give the corresponding result for the phase starts $v,u,w$. The identities leave the two residual lengths unevaluated.

The transfer uses a more general fact. Take any legal two-colour prefix starting at turn two, with a purely blue first tree and some blue in every term. [SixClass.Prefix.iff](TreeThree/SixClassPrefix.lean) proves that this literal prefix admits an optimal completion for any one of these five objectives exactly when it admits one for all of them. For the forward constructions, append successive [one-colour blocks](Phases.md). Earlier terms containing blue cannot embed into the new green trees. For the converse, a full optimal history has a fixed first purely green turn. The purely blue opening fixes the orientation of the colours, so the given prefix lies entirely in the optimal colour block.

## What the turn-seven cover proves

[SixClass.seven](TreeThree/SixClassSeven.lean) considers either row after its forced sixth move. The seventh tree still contains $z$. In a green-rooted tree the marked child must now be a direct copy of $z$ up to renumbering. A deeper occurrence would contain the forbidden double stem. The [direct-child lemma](TreeThree/SevenArms.lean) makes this precise.

If there are two other children, take one leaf from each. This uses all seven vertices and gives exactly $G(z,i,j)$ for $i,j$ each blue or green. Otherwise the tree is covered by $G(z,K)$ where $K$ has two vertices and avoids the patterns from turns two and three. In the proof, [SixReplay.seventh](TreeThree/SixReplay.lean) rules out every tree below $G(z,BG)$, including shorter alternatives. The two-leaf case gives mutual embeddings. The edge case of the cover only asserts an embedding *into* $G(z,K)$. The [seventh-move proof](Seven.md) excludes all those single-side alternatives by a common replay argument.

## Verification

After sourcing `env.sh`, run `lake build TreeThree.SixClassSeven`. This imports all six classification modules. Their printed axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
