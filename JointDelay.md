# Two families of early moves cannot coexist

**Paper argument, 24 December 2026 UTC.** The dichotomy has no Lean certificate. The [obstruction for words](#words-of-avoiders) below is verified separately. The [forced second triple](Elongated.md) rules out that proposed delay. The $EYQ$ branch for all small $Q$ now has a [direct Lean proof](TreeThree/JointThird.lean).

Use uncapped Three at $m=2^{48}-1$, $d=m-1$, $t=3m+2=844424930131967$. Each unlabelled arm has at least three vertices. At index $i$ starting at zero, the sum is at most $t+i$. Match arms by a permutation and injective meet-preserving embeddings with moving roots. Let $A,E,Z$ be stars on $m,m+1,m+2$ vertices respectively. Let $U$ add a unary parent, $H(V)$ make a root with $d-1$ leaf children and one child $V$, and $P_j$ be a path on $j$ vertices. Write $Y=H(P_2)$. Juxtaposition denotes an unordered triple. Say that a move blocks a target if it embeds into the target.

## Dichotomy

Put $k=2^{699t}$. Let $D_h$ be the complete $d$-ary tree of height $h$ in **edges**, as in FullCode.full. In every longest play at least one statement holds.

1. No move at index below $k$ blocks $YYD_{2t}$.
2. No move at index below $k$ blocks $EYD_{2t}$.

In particular one whole family of targets is protected, either $YYQ$ or $EYQ$, simultaneously for **all** trees $Q$ avoiding $E$ and of size at most $2t$. Every eligible member of that family occurs after the first $k$ moves. The same holds for every eligible predecessor. Indeed [FullSize.fit](TreeThree/FullSize.lean) embeds $Q$ into $D_{2t}$. Both target families have cost at most $2m+2+2t\le t+k$. Insertion as in [MixedDelay.forced](TreeThree/MixedDelay.lean) applies in the protected branch. The preliminary play below already proves every optimum has length greater than $k$.

If $YYY$ occurs early, this forces the second branch. For example neither $EYY$ nor $EYX$ with $X=U(A)$ can then occur early. If $EYY$ or $EYX$ occurs early, the first branch applies and $YYY$ is delayed. The order of the blockers does not matter.

For the two targets $YYD_3,EYD_3$ one may instead take $k=2^{999t}$ using $b=2^{600}$ below. This includes all the examples just given. The choice of family may depend on the optimum and need not agree at the two cutoffs. Indeed $X,Y$ enter $D_2$.

## Why the simpler recoding fails

A tree avoiding $Y$ has only pure stars at vertices of degree at least $d$. A first attempt replaces a singleton by $A$, a pure star with $r\ge d$ leaves by $U^{1+r-d}(A)$, and retains all other roots with an extra dummy leaf at unary roots. On $E$ the result is $U^2(A)$. On $X$ the result is $[U(A),\ell]$ with $\ell$ a leaf. The former enters the latter but $E$ cannot enter $X$ by degree.

In fact no fixed order-reflecting code taking every $Y$-avoider to a $Y$-avoider can exclude $E$ from **all** outputs. Otherwise iterating the code from $E$ gives an infinite bad sequence. A comparison between two iterates would reflect back to $E$ entering a positive iterate. See [StarObstruction.obstruction](TreeThree/StarObstruction.lean) for a verified instance on the high arms. [Opening](Opening.md#why-the-entire-00-row-cannot-be-dropped-by-a-uniform-reflection) uses a counting obstruction under a size restriction. It does not exclude exchanges tailored to a prefix or using several arms together.

## Two blockers give a bounded third case

Suppose both blockers occur before $k$. Discard all moves through the later one, writing $p$ for its index. Every subsequent move avoids $AEE$ by the verified first move and avoids both targets by transitivity. Write $D=D_h$ with $h=2t$ or $h=3$.

Classify each remaining move once. Write $F_J(V)=[J,V]$ for a new root on those children.

1. If an arm $L$ misses $A$, use $(L,F_E(V),F_E(W))$ for the remaining arms $V,W$.
2. Otherwise if an arm $T$ misses both $E$ and $Y$, use $(T,F_Y(V),F_Y(W))$. Keep $T$ unchanged.
3. Otherwise each arm receives $E$ or $Y$. Every arm must avoid $D$. Indeed, suppose one receives $D$. Of the two remaining arms, at most one receives $E$ because all arms receive $A$ and $AEE$ is excluded. They therefore receive $Y,Y$ or $E,Y$, contradicting one of the two exclusions. This is the point of requiring both blockers.

For type 3 apply [FullCode.compile](TreeThree/FullCode.lean) at height $h$ to all three arms $T_i$. Each output $c(T_i)$ avoids both $E$ and $R=D_{2h}$. Use

$$
(E,Y,[R,c(T_1),c(T_2),c(T_3)]).
$$

The packed arm contains $Y$ via $D_2$ and misses $E$ by degree. Its branching root has four children. It cannot dive into another code because the packed arm contains $R$. It cannot dive into $R$ itself by size. On alignment $R$ must take $R$ and the three codes compare in some permutation, reflecting to the original arms.

Different types are incomparable. Type 1 alone lacks an $A$ and has two arms containing $E$. Type 2 has at most one such arm by $AEE$ and degree, and type 3 exactly one. Type 3 cannot enter type 2 because every arm of type 3 contains $E$ or $Y$. Type 2 cannot enter type 3 because **both** guarded arms exceed $m+1$ vertices, while type 3 has only one such slot. Within types 1 and 2 both forks must take forks by their guard, leaving the unchanged arm to take its counterpart. Common-child cancellation reflects comparisons.

In each case add descending numbers $b-1,\ldots,0$ of unary parents to the last arm only. The comparisons are unchanged in the direction needed. Discard source padding, then the branching root forces passage through target padding at a matched fork or packed arm. Upper counts and the $E,Y$ tests persist. The strictly decreasing costs within a group prevent comparisons there.

## A protected preliminary play

Use the following rows. Each $J$ has $d$ children at its root. Write the nonleaf children in the subscript by their numbers of vertices, each a path, and fill the remaining places with leaves.

| Index | Triple | Cost |
|---:|---|---:|
| 0 | $AEE$ | $t$ |
| 1 | $YYY$ | $t+1$ |
| 2 | $ZYY$ | $t+2$ |
| 3 | $U(E)\,Y\,U(Y)$ | $t+3$ |
| 4 | $U(E)\,Y\,J_{2,2,2}$ | $t+4$ |
| 5 | $U(E)\,Y\,J_{3,2}$ | $t+4$ |
| 6 | $U(E)\,Y\,J_{2,2}$ | $t+3$ |
| $7+i$ | $U(E)\,Y\,H(V_i)$ | $t+|V_i|$ |

Take the [StarWarm.payload](TreeThree/StarWarmPayload.lean) sequence, whose length is at least $2^{1000t}$, with $2\le|V_i|\le7+i$ and degree at most six. Row zero fails into the others by upper count. Row one fails since $Y$ misses both $Z$ and $U(E)$. Row two fails since $Z$ cannot enter any later arm. From row three on cancel $U(E)$ and $Y$. No target after $U(Y)$ has a proper subtree containing $Y$. The next three rows require three nonleaf children, then two including a path of length three in vertices, then two. These roots cannot dive because every proper subtree of each later varying arm lacks degree $d$. Every $H(V_i)$ has only one nonleaf child. Within the final family alignment and cancellation reflect the comparison of the $V_i$.

All rows miss type 1 by its low arm. Row zero misses types 2 and 3 by upper count. Every other row has each arm containing $E$ or $Y$ and therefore misses type 2. Row one misses type 3 because $Y$ misses its literal $E$. The remaining rows require an upper arm strictly larger than $E$.

## Payment

For $h=2t$, take $b=d|D_{2h}|+4$, the StarHigh fee. The unpadded cost at original allowance $r$ is at most $br+b$. The compiler uses at most $(d|D_{2h}|+2)|T_i|$ per arm, and the fixed cost $|D_{2h}|+2m+3$ fits $b$ by $d\ge6$ and $|D_{2h}|\ge m$. The other two cases cost at most $r+2m+4$. Thus a copied group fits from allowance $br+2b$.

By StarHigh.feeBound, $b\le 2^{300t}$. Therefore at the first old allowance $r=t+p+1$,

$$
b(r+2)\le 2bk\le 2^{999t+1}\le 2^{1000t}.
$$

Here $t+p+3\le 2k$. For $h=3$, StarTypes.actualFunds supplies the corresponding prices for $b=2^{600}$, and [MixedDelay.room](TreeThree/PrefixReplay.lean) applies with $k=2^{999t}$. In either case the preliminary play is longer than $p+1$ and covers the first group. Each group pays for the next increase. This gives a strictly longer legal play, a contradiction.

The argument does not select which branch of the dichotomy occurs or decide the second move. It gives no change to either global endpoint.

[Independent review](PRIOR_ART.md#two-families-of-blockers) · [Why a uniform code fails](PRIOR_ART.md#when-the-code-stays-inside-the-original-class)

## Words of avoiders

**Separate Lean result.** See [WordObstruction.obstruction](TreeThree/WordObstruction.lean) and [WordObstruction.escape](TreeThree/WordEscape.lean). Take $d\ge3$ and let the input class consist of all trees containing $A$ and missing $Y$. Could we encode one input tree as a word of $Y$-avoiders of uniformly bounded degree? In a comparison between words each source letter must embed into a distinct target letter, in order. Assume any such comparison reflects to an embedding of the original trees. The lengths can be arbitrary. The letters need not contain $A$.

Choose $b\ge d$ strictly above the alleged degree bound. Place the letters, in order, as side branches on a binary spine ending in the $b$-leaf star. The spine contains $A$ and misses $Y$. The fork degree is too small for the root of $Y$ and the terminal has no extended leaf. It misses the $(b+1)$-leaf star too. Any comparison of spines reflects a subsequence comparison of letters. A continuation cannot enter a side since it contains the terminal star, and no nonempty spine fits in that terminal by size.

Composition now gives a comparison-reflecting self-map of the input class that excludes its member the $(b+1)$-leaf star. This contradicts [StarObstruction.returns](TreeThree/StarObstruction.lean). The same argument covers unordered lists because a subsequence comparison supplies a multiset comparison.

If some output letters may contain $Y$, [SevenPath.compile](TreeThree/SevenPath.lean) at parameter $d-2$ gives a single-tree code of degree at most $d$ and size at most $d$ times the input size, avoiding both the pair and split patterns of that module. It preserves the occurrence of $A$, so some output must contain $Y$ by the preceding obstruction. Neither result excludes an exchange tailored to a single finite suffix. [Prior work](PRIOR_ART.md#words-of-avoiders).
