# Five successive pair games

**24 December 2026 UTC.** Lean removes the entire choice of the upper tree from the length calculation in the [marked product](MarkedBlock.md). Both orders of the two small side shapes attain the same maximum in the full Three game. The first remaining calculation is the longest pair game with **two spare vertices**. Its answer is unknown. Neither endpoint for TREE(3) changes.

## Rules and result

Take $b=2^{48}$ and $t=3b-1=844424930131967$. In Three, the initial allowance $t$ covers the total vertex count of three unordered one-colour trees of size at least three each. The allowance grows by one per turn. No earlier triple may match into a later one. Matching pairs the arms bijectively by injective meet-preserving embeddings, with unordered siblings and moving roots. The original coloured game adds a fixed five vertices to the cost.

Write $S_i$ for a centred star and $P_i$ for an end-rooted path on $i$ vertices. Set $A=S_{b-1}$, $E=S_b$, $Z=S_{b+1}$ and extend one leaf of $A$ by an edge to obtain $Y$. A middle tree takes $Y$ and misses $E$. An upper tree takes $E$ and misses $Y$. Use $U$ for a unary parent, $\ell$ for a tip and brackets for a new root with the listed children. Put $D(X)=[E,X]$.

The first two triples are $A,E,E$ and $Y,Y,Y$. The product starts immediately afterwards. [SingleSide.rows](TreeThree/SingleSideRows.lean) gives this order in every longest Three play.

1. Play five individual terms with middle arms $Y,Y$. Their uppers are $Z$, $U^2 E$, $[E,\ell,\ell]$, $D(T)$ and $D(R_4)$.
2. Hold the upper fixed through each of five complete rows. Within a row play a longest game of unordered middle pairs for its starting allowance.
3. Play the unmarked remainder optimally with the allowance then available.

The two compatible patterns are as follows.

| Side $T$ on turn 844,424,930,131,977 | Side $R_4$ on turn 844,424,930,131,978 | Side $R_3$ throughout the first row |
| --- | --- | --- |
| Fork $S_3$ | Path $P_4$ | Path $P_3$ |
| Path $P_3$ | Star $S_4$ | Fork $S_3$ |

[SingleSide.uppercase](TreeThree/SingleSideBridge.lean) gives necessity through those two turns of every longest TREE(3) play in one common colour frame. [SingleSide.attain](TreeThree/SingleSideAttain.lean) proves the existence of a longest unrestricted **Three** play for each pattern. This latter assertion concerns the triple game. It does not separately construct both full coloured histories.

## Calculating the length

Let $a(r)$ be the maximum length for unordered pairs of middle trees with starting sum allowance $2b+r$. Lean's [FivePair.spec](TreeThree/FivePairLength.lean) uses a fixed $E$ as a third arm, so its displayed budget is $3b+r$. The fixed arm costs exactly $b$. The other two arms can match in either order.

| Fixed upper | Size | Spare vertices for the pair at the start of the row |
| --- | --- | --- |
| $D(R_3)$ | $b+4$ | $r_0=2$ |
| $D(P_2)$ | $b+3$ | $r_1=3+a(2)$ |
| $D(\ell)$ | $b+2$ | $r_2=F(r_1)$ |
| $UE$ | $b+1$ | $r_3=F(r_2)$ |
| $E$ | $b$ | $r_4=F(r_3)$ |

The first row starts at $t+7$, leaving $2b+2=562949953421314$ after paying for its upper. Each row contributes $a(r)$ turns. Between rows the upper costs one vertex less. Hence $F(r)=r+1+a(r)$. With $H=F^{5}(2)$, where the exponent denotes iteration, the five individual turns and five rows take exactly

$$
5+\sum_{i=0}^4 a(r_i)=H-2
$$

turns. There is no sixth row. The five increments of one exactly account for the five individual turns.

[FivePair.stages](TreeThree/FivePairLength.lean) gives the full Three length $H+N$, where $N$ is the maximum unmarked length at $t+H$. [FivePair.product](TreeThree/FivePairProduct.lean) gives $H-2$ as the maximum for the product itself. To see why the boundary is unique, lengthening the product moves the start of the same unmarked game later. Its best length cannot decrease, since a play at a smaller allowance still fits. The total therefore increases strictly.

## Why the two patterns suffice

After [the fifth triple](FifthStar.md), the part above the one-tip row has a single nonleaf child beside $E$. [The least upper](TreeThree/SingleSideBase.lean) is $D(P_2)$, of size $b+3$. At $t+5$ there is one spare vertex and two covers, $D(S_3)$ and $D(P_3)$. [The cut](TreeThree/SingleSideSplit.lean) sets aside the whole $D(P_2)$ row. The first higher move has to spend the spare vertex on the upper, leaving $Y,Y$.

Now every later side in this higher part must omit the chosen side. [Cancelling the common child](TreeThree/GuardPair.lean) works even if it appears twice. Avoiding $S_3$ forces a path. Avoiding $P_3$ forces a star. In either case the [remaining uppers compare by size](TreeThree/SingleSideRay.lean). Their least size $b+4$ exceeds the $b+3$ limit of the preceding cut. Instead apply [OneCover.row](TreeThree/OneCoverRow.lean) at $t+6\le 8b$ with one spare vertex and [a legal size-four side](TreeThree/SingleSideClass.lean). This forces one $D(R_4)$ with $Y,Y$, then the complete $D(R_3)$ row. The proof requires only these two side sizes and the order on survivors. It avoids the general scalar conjecture in [part II](FiveUpper.md).

To switch patterns, [transfer the first row](TreeThree/SingleSideTie.lean) at unchanged cost and keep every middle pair. The two preceding individual terms still fit and cannot enter that row. [The earlier and later terms](TreeThree/SingleSideSeparate.lean) permit the substitution. This proves the tie even though the remaining star sizes are bounded and the path sizes need no such bound.

## What would advance the evaluation

[FivePair.factor](TreeThree/FivePairProduct.lean) gives $a(r)=p(r)+u(b+r+p(r))$ for $r\ge2$. Here $p$ is the pair maximum with both trees strictly larger than $Y$ and $u$ is the maximum for one middle tree at the indicated vertex allowance. At $r=2$ both strict trees initially have exactly $b+1$ vertices. [The ten possible pairs and a test for one opening](StrictSeeds.md) follow from this small excess. [Two double elongations](InsideOpening.md) must start this row, which also determines the eighth triple given the side pattern. [A compulsory family in all five rows](InsideFive.md) follows from the allowance earned in each strict part. We still need the optimal continuation of the first pair, the one-tree length, the later inputs of $a$, the unmarked remainder and the other compulsory games. The existence proof for $a$ supplies no numerical evaluation.

The [independent test](tools/five_pair.py) checks small side shapes, duplicate stars, 44,800 directed comparisons across the two patterns and 1,024 samples of the allowance arithmetic. Run it with Python 3.10 or later.

    python3 -B tools/five_pair.py

See the [prior work and review](PRIOR_ART.md#five-complete-pair-rows) for earlier path and star examples and the limits of the search.
