# The seventh tree has two blue leaves beside the large branch

**Every longest TREE(3) game starts with one of the two rows below**, up to renaming. They differ at turn four. That choice determines all three following moves. Lean verifies the [classification of every optimum](TreeThree/Seventh.lean). [The later comparison](Nine.md) shows the rows tie.

![Both openings through turn seven. A fork or a path on turn four fixes the next three trees.](paper/openings.svg)

[The turn-eight continuation](Eight.md) now shows that the same choice also fixes the eighth tree.

Start with a red singleton, a blue edge, and a blue vertex with two green children. Write $B$ and $G$ for blue and green, $G(X,Y)$ for a green root with children $X,Y$, and consecutive letters for a path. Let $F=B(G(G,G))$ and $L=BGGG$.

| Turn 4 | Turn 5 | Turn 6 | Turn 7 |
|---|---|---|---|
| $F$ | $BGGGG$ | $G(G(L))$ | $G(L,B,B)$ |
| $L$ | $B(G(G,G,G))$ | $G(G(F))$ | $G(F,B,B)$ |

Both extra leaves must be blue. A mixed pair loses at least five moves and a green pair loses at least two. Putting the two spare vertices in a single side branch loses at least seven. These margins are for the restricted block where every tree contains blue. Each loss holds even when the fourth move is fixed. The full-game theorem excludes these alternatives from every optimum without claiming the same numerical margins there.

[Seven.three](TreeThree/Seven.lean) first gives a list of six candidates, with all three unordered pairs of leaf colours in each row. [Seventh.three and Seventh.margin](TreeThree/Seventh.lean) narrow the list to the two rows above. [SixClass.three](TreeThree/SixClassHistory.lean) and the [sixth-move guide](SixClass.md) give the first six turns. These results use the moving-root, colour- and meet-preserving order.

## How the single side branch loses

Call the remaining four-vertex pattern $z$. Turn six forbids $G(G(z))$. Each later tree containing $z$ is consequently either a copy of $z$ or has a green root with a direct copy of $z$ as a child. An occurrence below two green ancestors would give the forbidden tree. The earlier blue-rooted tests bound each blue subtree by $z$. The [seventh-turn cover](TreeThree/SixClassSeven.lean) reduces the remaining alternatives to a tree embedding in $G(z,K)$ for a two-vertex tree $K$.

Suppose that alternative was played. Every later tree then avoids $G(z,K)$. Call a later tree marked if it contains $z$. In a marked tree with a green root, every child other than the copies of $z$ must avoid $K$. Otherwise a copy of $z$ and that other branch would realize the two required arms.

In a marked tree $X$, replace each copy of $z$ by $K$, obtaining $H(X)$. When the whole tree is $z$, set $H(X)=K$. The [arm comparison](TreeThree/SevenArms.lean) handles the subtle case in which an unchanged arm of the source matches a replacement $K$ on the target side. The unchanged arm avoids $K$ and embeds in it. It must have only one vertex, because a comparison at equal size is reversible. Both colours occur in $z$, so the original comparison holds. This works even for $K=GB$, which does not itself embed in $z$. A nontrivial marked root cannot dive into a shortened child since it contains $G(K)$, absent from every such child.

Use the following two codes for the old suffix.

| Old tree | Replay tree |
|---|---|
| Marked $X$ | $G(z,H(X))$ |
| Unmarked $X$ | $G(G(G(K)),X)$ |

Both cost at most five additional vertices. Each marked code contains $z$, absent from each unmarked code. In the other direction, a full unmarked code needs its dummy $G(G(K))$ inside a child at a root match. That dummy cannot fit inside $z$ or $H(X)$. A dive of the whole code forces the same contradiction. In comparisons between two unmarked codes identical dummy arms cancel, including when the arms exchange places. [SevenCode](TreeThree/SevenCode.lean) verifies the cost, exclusions, and reflection of embeddings.

Replace turns 5 through 7 by the [ten legal preliminary moves](TreeThree/T5WideFront.lean) on turns 5 through 14. They contain $z$ and cannot enter a marked code with just one additional arm avoiding $z$. They also cannot enter unmarked codes. Replay the old turn 8 at turn 15, with seven more vertices available, and continue. This gives seven more moves in the blue-containing block. [SevenReplay.margin and skip](TreeThree/SevenReplay.lean) prove the comparison including the case of an empty continuation. This closes the single-branch case without assuming the more general exchange from [Layered](Layered.md).

## Why the two leaf colours matter

Keep one copy of $z$ distinguished at a marked green root. All other children are its side arms. In each comparison below, the replacement prefix and the replay are legal in the restricted colour game with the same fourth move. The prefix may block some of the original trees, so later moves must be encoded. The replay recovers every original comparison from any comparison of codes.

### A mixed pair loses at least five moves

After $G(z,B,G)$ the side forest cannot have a blue vertex on one arm and a green vertex on a distinct arm. A side forest with two or more arms is therefore entirely green or consists of bare blue leaves. A single arm may have both colours. If it contains $z$, it is itself a copy of $z$. Set that exceptional tree $G(z,z)$ aside. It can occur at most once.

Write $P_j$ for a green path of $j$ vertices. Use the original turns five and six. On turns 7 through 13 play the following side forests, each beside $z$ under a green root.

| Turn | Side arms |
|---|---|
| 7 | $B,B$ |
| 8 | $BG,G$ |
| 9 | $B,P_3$ |
| 10 | $B,P_2,G,G$ |
| 11 | $B,P_2,G$ |
| 12 | $B,P_2$ |
| 13 | $z$ |

The [prefix check](TreeThree/MixedFront.lean) includes all cross comparisons with the marked codes. Replay the old continuation from turn 8, omitting the exceptional tree if present. The first replay turn is 14.

| Original | Replacement |
|---|---|
| $z$ or $G(z)$ | Unchanged |
| $k\ge1$ bare blue side leaves | One blue leaf and $k-1$ green leaves |
| Nonempty all-green side forest | Add one separate side arm $P_2$ |
| One mixed arm avoiding $z$ | Unchanged |
| Unmarked tree $A$ | $G(B,B,B,A)$ |

The pure-green code needs a nonleaf green side, absent in the blue-leaf code. Conversely the blue-leaf code requires blue on a side. An unchanged single mixed arm cannot enter a leaf or an all-green arm. Identical $P_2$ arms cancel in comparisons of pure-green codes. For the unmarked code, a root match would require at least three children containing blue in the target. Each marked code has at most two. A dive into an unchanged arm recovers an original comparison. A dive of the whole unmarked code into the four-vertex tag or into a small added arm is too large.

The maximum overhead is four vertices. Even with the deletion, every replay turn is at least five later than the old turn. See [shape classification](TreeThree/MixedShape.lean), [marked comparisons](TreeThree/MixedOrder.lean) and [unmarked comparisons](TreeThree/MixedLow.lean).

### Two green leaves lose at least two moves

After $G(z,G,G)$ there is at most one side containing green. Call it $X$ when present. All remaining sides are bare blue leaves, say $k$ of them. A second copy of $z$ is allowed as $X$. Play the side forests $(B,B)$, $(B,P_2)$ and $(P_2,P_2)$ on turns 7, 8 and 9. The replay starts on turn 10.

Keep $z$ itself unchanged. For a marked green root, replace the $k$ blue leaves by $k$ green leaves and include one more side arm as follows.

| Old distinguished side | New distinguished side |
|---|---|
| Absent | $P_2$ |
| Entirely green $X$ | $G(G(X))$ |
| Both colours, including the case $X=z$ | $X$ |

An unmarked $A$ becomes $G(B,A)$. This costs two vertices, exactly the extra allowance. For a marked comparison cancel one copy of $z$. The remaining distinguished arm needs at least two vertices, so it cannot fit in a leaf. This forces a comparison of the distinguished arms and preserves the order on $k$. For two all-green sides the two new unary levels cancel.

Here $A$ must contain blue. In a root match to a marked code its only possible destinations are the original $z$ and an unchanged mixed side. A dive into a newly added all-green tree is impossible. This explains why the proof starts in the restricted colour game. See the [classification](TreeThree/GreensShape.lean), [prefix](TreeThree/GreensFront.lean), [order proof](TreeThree/GreensOrder.lean) and [unmarked cases](TreeThree/GreensLow.lean).

[LeafReplay](TreeThree/LeafReplay.lean) handles both arguments, including arbitrary interleaving of marked and unmarked terms. [LeafLoss.both](TreeThree/LeafLoss.lean) instantiates them in the two opening orders. No sorting conjecture from [Layered](Layered.md) is used. The conditions in [BlueOnly](TreeThree/BlueOnly.lean) are discharged by [Seventh.gaps](TreeThree/Seventh.lean).

## What remains to compute

For each row let $R$ be the greatest possible number of unrestricted moves from turn 8 avoiding the earlier trees. The first red singleton already excludes red. Then

$$
\mathrm{TREE}(3)=7+\max(R_F,R_L).
$$

[Seventh.tree, Seventh.compare and Seventh.tie](TreeThree/Seventh.lean) prove this formula and agreement between the two-colour restricted and unrestricted comparisons. [SevenClocks.sameWinners](TreeThree/SevenClocks.lean) also handles the intermediate phases. A winning row can be extended to an optimum for any choice of the first colour. Neither maximum has been evaluated. [The tie proof](Nine.md) splits the game after turn nine to handle the [failure of the multiset exchange](Layered.md#a-failed-stronger-exchange-and-the-remaining-question).

## Why exchanging the two patterns fails

The [spare-tag test](TreeThree/Spare.lean) isolates a difference between the two continuations. Write $z=B(D)$, so that $D$ is a three-vertex green path in the first row and a green fork in the second. Test a source $G(z,X)$ of size eight against $G(z,z)$ of size nine.

| Green side $X$ | $z=L$ | $z=F$ |
|---|---|---|
| Path on three vertices | Embeds | Does not embed |
| Fork on three vertices | Does not embed | Embeds |

[Spare.opposite](TreeThree/Spare.lean) proves all four entries. Simply switching $F$ and $L$ can create a forbidden comparison in either direction. These tests concern individual embeddings. They do not determine the better opening.

For entirely green forests $A$ and $C$, [Spare.criterion](TreeThree/Spare.lean) shows that $G(z,A)$ embeds in $G(z,z,C)$ exactly when the arms of $A$ can be assigned injectively to the arms of $C$ together with one additional arm $D$, respecting embeddings. Matching the first $z$ uses up one of the two tags. Each green arm entering the other tag must dive into its green part.

There is a uniform way to remove this dependence for these comparisons. Insert a copy of $D$ into the **source**. Then $G(z,D,A)$ enters $G(z,z,C)$ exactly when the arms of $A$ can match the arms of $C$ alone. The copies of $D$ cancel, even if the matching originally placed them elsewhere. [Spare.paid and price](TreeThree/Spare.lean) prove the equivalence and the exact three-vertex cost. A [full translation](OpeningShift.md) now costs just one extra vertex per allowance and includes all the other kinds of moves. The same-budget problem remains open. A finite test rules out any fixed substitution preserving all legal one- and two-move continuations at the actual allowance.

Run `lake build TreeThree.Seventh TreeThree.Spare` after sourcing `env.sh`.
