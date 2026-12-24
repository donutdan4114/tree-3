# Delaying three unary extensions

**Lean result, 24 December 2026 UTC.** [SixList.delayed and forced](TreeThree/SixList.lean) prove a delay and subsequent membership in every optimum. The growing Three game starts with allowance $t=3m+2=844424930131967$, where $m=2^{48}-1$ and $d=m-1$. The allowance increases by one per move. Every arm has at least three vertices. Match triples by permutation, with moving roots and injective meet-preserving embeddings in each monochrome arm. Set $A=S_m$, $E=S_{m+1}$ with stars indexed by vertices. Write $U$ for a new unary parent, $X=U(A)$ and $Y$ for extending one leaf of $A$ by an edge.

**Claim.** In every longest play no move at zero-based index $p<k=2^{999t}$ embeds into $X^3$. The play after those $k$ moves must contain $X^3$ itself up to shape. Together with [SevenList](TreeThree/SevenList.lean), this leaves six entries. A [further reduction](TwoRows.md) leaves two of these six. [The second triple is now forced](Elongated.md). The lengths of the residual games remain unknown. Neither global bound changes.

## Six possibilities for turn 844,424,930,131,973

[SixList.uppercase](TreeThree/SixList.lean) fixes the same colour choices and four-vertex side branch on both consecutive turns. On the first, the three varying arms are $A,E,E$. On the second they must be one of the following unordered triples. Write $Z=S_{m+2}$.

| Triple | How to draw the three arms |
|---|---|
| $Y^3$ | Extend one leaf of each of three copies of $A$ by one edge. |
| $EX^2$ | Use $E$. Put a new parent above each of two copies of $A$. |
| $EXY$ | Use $E$. Add a parent to one $A$ and extend a leaf of the other. |
| $EY^2$ | Use $E$. Extend a leaf of each of two copies of $A$. |
| $AZX$ | Use $A,Z$ and a copy of $A$ with a new parent. |
| $AZY$ | Use $A,Z$ and a copy of $A$ with one leaf extended. |

The arm budget on the second turn is $t+1$, five below the size of the full tree. The [first reduction](Thirteen.md) leaves thirteen possibilities. [The mixed exchange](SecondStar.md) eliminates $X^2Y$ and $XY^2$. [The nonstar upper exchange](SecondUpper.md) eliminates four more, leaving the table together with $X^3$. The proof below removes that last extra entry. It also shows that a longest play must contain $X^3$ later. This is a list of **necessary possibilities**. It does not establish which rows occur in an optimum.

The [three fixed questions](AfterStars.md#three-fixed-questions-on-six-rows) at $t+2$ distinguish the six possibilities in this order. [Lean verifies the answers conditional on the row](TreeThree/SixTests.lean). The [finite table](AfterStars.md#counting-and-identifying-the-short-list) gives a different count of omissions at $t+2$ for each row. The counts have no Lean certificate. The [first two answers are now known](TreeThree/TwoRows.lean).

## One deficient slot

By the verified first move every later all-high triple, meaning all three arms contain $A$, has at most one arm containing $E$. Suppose a move at index $p<k$ embeds into $X^3$. Every subsequent triple must have some arm $T$ missing $X$, since otherwise that earlier move would embed. The case where $T$ is the unique arm containing $E$ is allowed.

Each child subtree of $T$ misses $A$, since otherwise $U(A)$ enters $T$. List those children in any order as $T_1,\dots,T_n$. Replace their common root by a binary spine

$$C(T)=[T_1,[T_2,[\ldots,[T_n,A]]]],$$

where brackets denote a new root on the indicated children. An empty list gives $A$. Here and below $\ell$ denotes the one-vertex tree. Put $D=[A,\ell,\ell]$.

The code contains $A$ but misses $E,Y,D$. All three forbidden shapes contain $A$, so none enters a side. Their roots have degree greater than two, so none aligns with a spine fork. The terminal $A$ is too small. For the same reasons each continuation, even the terminal, misses every target side in the direction from continuation to side. A nonempty spine cannot enter a terminal by size. In a comparison of two nonempty spines the source may therefore skip target forks, then must send its continuation to the target continuation and its side to the target side. Iteration sends the source sides to distinct target sides in order. This gives an injection of the original children witnessing $T\le T'$ at aligned roots. No canonical ordering is needed. The size is

$$|C(T)|=|T|-1+n+m\le 2|T|+m.$$

[UnaryCubeSpine](TreeThree/UnaryCubeSpine.lean) verifies the encoding, reflection, positive marker, three exclusions and size estimate.

## Replay

Write $F_J(V)=[J,V]$. Use two types, choosing one permissible orientation of each suffix triple.

1. If an arm $L$ misses $A$, output $(L,F_E(V),F_E(W))$ for the two remaining arms $V,W$.
2. Otherwise use $(C(T),F_Y(V),F_Y(W))$ with $T$ as above.

In type 1 the first arm misses $A$ and the other two contain $E$. In type 2 every arm contains $A$, and at most one contains $E$. Indeed the fork root has degree two and $Y$ misses $E$, so it takes an original occurrence in $V$ or $W$ to produce one. Hence different types never compare. In the first type both $E$-guarded forks must match forks, and in the second both $Y$-guarded forks must match forks because $C(T)$ misses $Y$. The remaining slot thus matches its counterpart. Comparison reflects by common-child cancellation in the forks and the spine argument. Unary padding on the last fork preserves the tests and the reflection. Discard source padding and use the branching root to pass through target padding. The Lean ingredients for these steps include [GuardPair.cancel](TreeThree/GuardPair.lean), [ArmReplay.stemCancel](TreeThree/ArmReplay.lean), StarTypes.padThree and the low case of StarTypes.lowCompare.

Use $b=2^{600}$ copies of each output with $b-1,\ldots,0$ unary parents over the last fork in that order. This decreases the cost strictly within the group. Unpadded costs are at most $r+2m+4$ and $2r+3m+4$ respectively if the original allowance is $r$. In both cases $br+b$ suffices. The whole group fits from allowance $br+2b$. The complete replay has $b$ times the original suffix length, with each group paying for the increase to the next.

[UnaryCubeImage](TreeThree/UnaryCubeImage.lean) checks the two classes and padded comparisons. [UnaryCube.code](TreeThree/UnaryCube.lean) combines the proofs including the price.

## Protected prefix

Row zero avoids the first image type by the low arm and the second by upper count. Each arm in every later row contains at least one of $E,Y,D$, all three of which contain $A$. This fails at the first slot of each image.

| Index | Triple | Cost |
|---:|---|---:|
| 0 | $AEE$ | $t$ |
| 1 | $EYY$ | $t+1$ |
| 2 | $YYY$ | $t+1$ |
| 3 | $EYD$ | $t+3$ |
| 4 | $YYU(D)$ | $t+4$ |
| 5 | $YY[U(A),\ell,\ell]$ | $t+4$ |
| 6 | $YY[A,\ell,\ell,\ell]$ | $t+4$ |
| 7 | $EDD$ | $t+5$ |
| 8 | $YDD$ | $t+5$ |
| $9+i$ | $YY[A,V_i,\ell]$ | $t+2+|V_i|$ |

Use the existing [StarWarm.payload](TreeThree/StarWarmPayload.lean) sequence for $V_i$, with allowance $7+i$, length at least $2^{1000t}$ and maximum degree six. All six trees $D$, its three displayed one-vertex extensions, $[A,V_i,\ell]$ and the pure $A$ miss $E$ and $Y$. Their only vertices of arity at least $d$ are centres of pure copies of $A$. Each of the three extensions contains $D$ by stretching the root or child edge or by adding a leaf. Among $E,Y,D$ no two compare.

To check legality, first remove row zero by upper count. Among the remaining rows, the rows containing $E$ have middle pairs $YY,YD,DD$ in that order. These pairs are incomparable. Rows containing $E$ miss every later row without it. The earlier $YYY$ and $YY$-extension rows cannot enter $EYD$, $EDD$ or $YDD$ because each needs at least two slots containing $Y$. The row $YDD$ cannot enter the last family because $D$ misses $Y$. In the remaining $YY$-extension rows, including the last family, cancel the common two $Y$ arms. The three listed extensions are distinct shapes of equal size. The first two require a copy of $A$ rooted at depth at least two, absent from $[A,V_i,\ell]$. The third needs an aligned root of arity four. It cannot dive into $A$ by size or $V_i$ because the latter misses $A$. Within the last family, comparisons of $[A,V_i,\ell]$ must align by the same dive argument, and cancellation of the common $A$ and $\ell$ reflects the input comparison. This proves legality at the original increasing allowance. Some rows are deliberately smaller than the allowance. The replacement need only be legal.

[UnaryWarmBase](TreeThree/UnaryWarmBase.lean) checks the extensions of $D$ and the variable arm. [UnaryWarmMark](TreeThree/UnaryWarmMark.lean) assigns marks $4,1,0$ for $E,Y,D$ to the arms after the opening. An embedding must preserve the sum of the three marks. At the repeated sum 2 the proof cancels the common $Y$ arms. [UnaryWarm.actual](TreeThree/UnaryWarm.lean) checks the entire preliminary sequence.

## Consequence

Let $q$ be the protected length. As in [MixedDelay.room](TreeThree/PrefixReplay.lean),

$$b(t+p+1)+2b\le t+q,\qquad p+1<q.$$

Indeed $t+p+3\le 2k$ and $2bk=2^{601+999t}\le2^{1000t}$. Replace the prefix through the supposed blocker by the protected sequence and append all replay groups. The resulting legal play is strictly longer. At the cut after $k$ moves, $X^3$ remains live and costs $t+1$. The optimum is longer than $k$ by the protected sequence alone. Insertion at the cut, as in [MixedDelay.forced](TreeThree/MixedDelay.lean), now gives a mutually embedding representative in the suffix. The same insertion argument covers every eligible triple embedding into $X^3$.

## Limits

Exchanging $X$ and $Y$ in this proof does not work. A middle $Y$-avoider may have a copy of $A$ at arbitrary depth and many in different branches. Its children need not miss $A$. For instance $[D,\ell]$ avoids $Y$ while the code contains $D$ on its first side.

Even the reflection fails on this larger domain. Take $T=D$ and $T'=U(C(D))$. Both are middle and miss $Y$. The only vertices of arity greater than two in $T'$ are pure $A$ centres, so $D$ cannot enter $T'$. Yet $C(T')=[C(D),A]$ receives $C(T)$ in its first side. A different representation is needed.

[Independent review](PRIOR_ART.md#three-identical-unary-extensions) · [A different argument for two blockers](JointDelay.md)
