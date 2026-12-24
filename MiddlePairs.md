# From a product of three trees to one varying tree

**24 December 2026 UTC.** [Lean proves two more compulsory divisions](TreeThree/MiddleLength.lean) of the [marked product](MarkedBlock.md). The distinguished arm finishes all its strictly larger terms before becoming the plain star $E$. From then on, both remaining arms finish their strictly larger terms before either can equal the elongated star $Y$. Only one arm can still change at the end.

## The length equation

Put $b=2^{48}$ and $t=3b-1$. A middle tree contains $Y$ and avoids $E$. Let $W(u)$ denote the maximum length on single middle trees at initial allowance $u$. The product after the first two moves has maximum length $M$. Compute its three parts in this order.

| Length | What varies | Allowance at the start |
| --- | --- | --- |
| $a$ | A designated arm strictly larger than $E$ and two middle trees | $t+2$ |
| $p$ | Two middle trees strictly larger than $Y$, with $E$ fixed | $t+2+a-b$ for the pair |
| $q$ | One middle tree, with $E,Y$ fixed | $t+2+a+p-2b$ for that tree |

[MiddleCut.parts, factor and length](TreeThree/MiddleLength.lean) and [MiddleSingle.maximum](TreeThree/MiddleSingle.lean) give

$$
q=W(t+2+a+p-2b),\qquad M=a+p+q,\qquad Q(t)=2+M+N.
$$

$N$ is the unmarked remainder at allowance $t+2+M$. The Lean statements retain the fixed $E$ in the pair cost. The table deducts its $b$ vertices. This is an exact reduction. The lengths $a,p,q,N$ are still unknown. [A further paper argument](FiveUpper.md) would express the whole product through five calls to the same pair function.

**The endpoints of the first part are fixed.** It starts with $ZYY$ and ends with $U(E)YY$. Indeed, [UpperStar.star](TreeThree/UpperStar.lean) shows that a later designated arm missing $U(E)$ would be a star. Being strictly larger than $E$, it would receive $Z$, impossible after $ZYY$. Thus $U(E)YY$ fits every remaining term of that part. It is immediately affordable and compulsory, so it must be last. [Proof of minimality](TreeThree/MiddleEnd.lean) and [transfer to every optimum](TreeThree/MiddleLength.lean).

## Statement

Use the uncapped Three rules at $m=2^{48}-1$, $d=m-1$, $t=3m+2$. The cost is the sum of the three arm sizes, each at least three, on a budget increasing by one per move. Siblings and the three arms are unordered. Each tree embedding is injective, preserves meets and may move the root. Write $A,E$ for the stars of sizes $m,m+1$ and $Y$ for $A$ with one leaf extended. Write $U$ for a unary parent, and brackets for a new root over the indicated children. Comparisons and equalities of arms are up to tree shape.

Use [the verified cut](MarkedBlock.md) after $AEE$ into the marked block and then the remaining allowed unmarked block. In the marked block each arm contains $E$ or $Y$. Remove the compulsory initial $YYY$ of that block. The remaining marked play is optimal from budget $t+2$ in the following product.

* The first coordinate $W$ contains $E$ and misses $Y$. Write this class as $\mathcal W$.
* The other coordinates form an unordered pair $T,V$ in $\mathcal M$, the trees containing $Y$ and missing $E$.

Indeed, at most one arm can take $E$, by $AEE$. Some arm misses $Y$, by $YYY$. This is exactly the one upper arm, so it must be matched to the upper arm. The converse is automatic. In particular this formulation includes the third move $ZYY$. It does not need to identify that move.

**First division.** [MiddleCut.split](TreeThree/MiddleSplit.lean) proves that every optimal play of this product consists of a separately optimal block with $|W|>|E|$, followed by a separately optimal block with $W=E$. The first $W=E$ occurs at allowance strictly greater than $2^{999t}$. Equivalently, with $a$ the first block's optimal length, the product has length
$$
a+\operatorname{pair}_{\mathcal M}(t+2+a-(m+1)),
$$
where the last game is the unordered two-arm game on $\mathcal M$ at the indicated initial budget. This splits off a genuine lower-dimensional game but leaves both optima to be computed.

The class $|W|>|E|$ is upward in the product, and can be tested on arbitrary triples by the existence of an arm taking $E$ with strictly more than $m+1$ vertices. The other class permits a one-vertex extension in place, by putting a unary parent on one middle arm. Thus the generic TrioCutOpt.cut applies once affordability is proved. The second block is nonempty, since $EYY$ is immediately available after any first block.

## Coding the suffix at the first literal upper star

Let $s$ be the allowance at the first term $(E,C,D)$ of the second class in a proposed optimal play. Put $c=|C|$, $h=|D|$, choosing $c\le h$. Then $c+h\le s-m-1$. Every subsequent $(W,T,V)$ avoids $(E,C,D)$. Either some middle arm misses $C$, in which case name it $T$, or both miss $D$.

Use WordObstruction.escape at degree $d$. For any $W\in\mathcal W$ it gives a tree $f(W)$ missing $E$ and $P$, where $P$ is $A$ with two different leaves extended one edge each. It reflects embeddings on $\mathcal W$, and $|f(W)|\le d|W|$. Indeed $A\le E\le W$ and $Y$ is the excluded elongation in that theorem. The marker $P$ has size $m+2$, has maximum outdegree $d$, and misses $E$.

Put
$$
G=[C,P],\qquad G'=[D,P],\qquad R=U^3G.
$$
Their respective sizes are $g=c+m+3$, $g'=h+m+3$, $r=c+m+6$. All three belong to $\mathcal M$. The following images use $j=d-1,d-2,\ldots,0$ in that order for each source term.

1. When $T$ misses $C$, put $H=[G,f(W),[G,T]]$ and use $(E,H,U^j[R,V])$.
2. When both middle arms miss $D$, put $J=[G',f(W),[G',T,V]]$ and use $(E,R,U^j[R,J])$.

The new middle arms contain $Y$ through $C$ or $D$. They miss $E$ since all fresh branching vertices have fewer than $m$ children, and every constituent misses $E$. Hence each image is an allowed product term with literal upper $E$.

### Reflection and separation

In case 1, both $f(W)$ and $T$ miss $G$. In $H$ no subtree rooted at depth at least three can take $G$. Indeed all such subtrees are proper subtrees of a displayed $G$ or lie inside $T$ or $f(W)$. Consequently $H$ misses $R$, and its size strictly exceeds $r$.

Both middle arms of case 1 are larger than $R$. Exactly one takes $R$. Both middle arms of case 2 take $R$, with one literally $R$. These two tests exclude comparisons in either direction between cases. Within case 1 the slot taking $R$ is fixed. Within case 2, cancellation of the common $R$ leaves the larger slot. In either case a comparison $U^j[R,X]\le U^{j'}[R,X']$ implies $X\le X'$. Drop the source padding, dive through the target padding because the fork has two children, then apply GuardPair.cancel. Within a single source term the descending pads forbid comparisons by strictly decreasing cost.

For case 1 compare two $H$ packets. The source cannot enter the target guard by size or the target $f(W')$ since that misses $G$. Nor can it enter the target $[G,T']$, since the source root has three children and neither child of that fork can contain the source. Hence the roots align. The larger child $[G,T]$ must enter $[G,T']$ by size and the absence of $G$ from $f(W')$. Then $G$ must enter $G$, and $f(W)$ enters $f(W')$. Cancellation and reflection recover $T$ and $W$, and the other slot recovers $V$.

For case 2 compare two $J$ packets. Both middle variables and the code miss $G'$. The only potential dive is into $[G',T',V']$. But the source root has two different children taking $G'$, and this target has only one such child. A deeper dive is excluded by size or absence of $G'$. At aligned roots the larger child $[G',T,V]$ must go to $[G',T',V']$, then $G'$ to $G'$ and the codes to each other. MixPair.reflect on the larger child recovers the unordered pair. This establishes comparison reflection for all different source terms.

### Cost

If the old cost is $n$, the first image costs at most $dn+(m+1)+2g+r+3+j$, the second at most $dn+(m+1)+2r+2g'+3+j$. Both are bounded by $dn+4s$, since $c+h\le s-m-1$, $j<d=m-1$ and $s\ge 3m+4$. The first old tail term costs at most $s+1$, and each new group earns $d$ more units. Therefore any new starting allowance of at least $d(s+1)+4s$ suffices for the entire replay.

## Reaching the required budget

For $s<2t$ discard the whole product prefix through the first literal $E$. [JointWarm.rows](TreeThree/JointWarmRows.lean) supplies a play of length at least $2^{1000t}$ from $t+2$ with designated arms strictly larger than $E$. No such arm enters a replay term. This beats the discarded prefix and pays for replay since $d(s+1)+4s\le 2^{50}s<2^{1000t}$. [MiddleCut.delayed](TreeThree/MiddleOffer.lean) handles even an empty old tail.

For $s\ge2t$ suppose some later term $x=(W,T,V)$ has $|W|>m+1$ and cost greater than $s$. Keep the original product prefix strictly before $(E,C,D)$. Interpolate $E\le W$ to a tree $W_0$ of size $m+2$ between them by MarkedPruning.interpolate. Then $(W_0,Y,Y)$ has cost $3m+4$ and embeds into $x$. Apply MarkedTrim.chain to get $s-3m-3$ terms between these triples, at decreasing costs starting with $s$. Each has an upper arm larger than $E$, contains the two $Y$ arms in distinct slots, and is in the product by comparison with $x$. The retained prefix cannot enter these terms because it did not enter $x$.

The new allowance is $2s-3m-3$. Next play filler terms
$$
(E,U^{i+1}R,U^{j+1}R),\qquad 0\le i\le j.
$$
The preceding strict-upper terms cannot enter any filler. Both filler middle arms take $R$ and exceed it in size. Thus no filler enters either kind of replay image. The filler comparisons are precisely coordinatewise on sorted pairs, by their sizes and the unary chains. Their costs are $m+1+2r+2+i+j\le s+2m+14+i+j$. The initial available pair budget is at least $L=s-5m-17$.

In fact $s\ge 2t$ suffices here. At the actual $m$, $L-105\ge s/8$ for $s\ge 2t$. Use Sorted.rowsLower with 55 rows at $L$, giving length
$$
2^{55}(L-105)-L-5\ge 2^{50}s.
$$
This alone exceeds the replay budget, so appending the replay makes the game strictly longer. Thus every later strict-upper term must have cost at most $s$. The cut follows from TrioCutOpt.cut, and the first block's length is fixed by its own optimality. Conversely any two independent optimal blocks at the specified successive allowances concatenate, since no larger upper arm enters the literal $E$ slot.

## Scope

The argument does not use an assumption that either $C$ or $D$ is a literal $Y$. The earlier $EYM$ delay by itself need not cover the first literal upper arm. This proof uses two different images to handle both possible failures of a pair match. A [paper review](PRIOR_ART.md#two-divisions-inside-the-product) found no gap. See [packet reflection](TreeThree/MiddlePacket.lean), [copies](TreeThree/MiddleReplay.lean), [two descending stems](TreeThree/MiddleRows.lean), [payment](TreeThree/MiddlePay.lean) and [the exchange](TreeThree/MiddleOffer.lean). Neither global TREE(3) bound is changed.

## Further cut of the resulting pair game

[MiddleSingle.split](TreeThree/MiddleSingleSplit.lean) applies to the second block after stripping its fixed $E$ arm. Write $b=|Y|=m+1$. For **every** starting pair budget $v\ge 4b+5$, each optimal unordered pair play on $\mathcal M$ splits into pairs with both arms strictly larger than $Y$, followed by pairs with a literal $Y$. The latter is simply the single-arm game on $\mathcal M$ after deducting $b$ from its budget. The threshold holds at the actual start by the preceding delay. For the specific middle class here, [a sharper argument](PairThreshold.md) brings the starting requirement down to $2b+2$ and proves failure at $2b+1$.

To prove this, let $(Y,D)$ be the first literal-$Y$ pair, at current pair budget $u\ge v$. Every subsequent pair $(T,V)$ misses $D$ on both arms, since both take $Y$. Suppose a later pair with two strictly larger arms costs more than $u$. Prune both its arms to size $b+1$ while retaining $Y$, then interpolate to obtain $u-2b-1$ pairs at descending costs from $u$ through $2b+2$. This preserves membership in $\mathcal M$ because it contains the interval from $Y$ to each member. As before these pairs avoid the prefix before $(Y,D)$. One can also use MarkedTrim.chain with the fixed $E$ component retained throughout.

The new pair allowance is $2u-2b-1$. Append
$$
(Y,U^j D),\qquad j=2b+4,2b+3,\ldots,2.
$$
They fit because $b+|D|\le u$ and $u\ge4b+5$. There are $2b+3$ terms. No earlier two-strict pair enters one. Now replay each subsequent old pair as $(Y,[D,T,V])$. All these are legal class members because new roots have degree three, below $m$. No filler enters a replay pair, since $[D,T,V]$ misses $U^2D$ by the depth argument. Reflection is MixPair.reflect, with the fixed $Y$ cancelled. A first replay budget $2u+2$ suffices because $u+1+b+|D|+1\le 2u+2$. This is exactly what the fillers have earned, and the replay adds only constant cost per pair. Thus every later two-strict pair must be affordable already at $u$. Moving all of them to the cut and inserting $(Y,U(D))$ just before $(Y,D)$ rules out even one such pair.

In particular the original product after $AEE,YYY$ splits at two fixed cuts into a strict-upper product, a two-strict middle pair game and a one-variable middle game. All three parts are independently optimal at their successive starting allowances, and can be concatenated. This last argument works more generally with any class of finite rooted trees with a least element under embedding, closed under unary parents, the displayed ternary packet, and interpolation above the minimum.

## Which targets are now compulsory

By [MiddleCut.many](TreeThree/MiddleSplit.lean), the first part alone has length at least $2^{1000t}$ by [JointWarm.rows](TreeThree/JointWarmRows.lean). Thus the first literal $E$ in the product has allowance at least $t+2+2^{1000t}$. Any target $EMN$ with both other arms missing $E$ then avoids every earlier blocker, regardless of their sizes. The original $AEE$ needs two copies of $E$, $YYY$ cannot enter $E$, and no strict upper arm has a destination. By insertion, every such eligible target affordable at the cut occurs in the full Three game. [MiddleCut.forcedAt and forced](TreeThree/MiddleFree.lean) prove this even for eligible predecessors of those targets. In particular all such predecessors of cost at most $t+2+2^{1000t}$ occur after at least $2^{1000t}$ product moves. This removes the individual arm-size limits in [the earlier proposal](FreeTargets.md) on delaying blockers.

[Finite checks](tools/middle_pairs.py) exercise the packet comparisons and their prices for $m=5,8,12,20$, including the unrestricted slot holding a copy of the guard itself. Run them separately with `python3 -B tools/middle_pairs.py`. The default uses all ten upper samples for price and filler checks and two for pairwise comparisons. An optional `--all-uppers` run increases those comparison counts by a factor of 25. It is expensive. The two default comparison totals were 7,454,640 and 174,540. These tests cannot establish the cuts.
