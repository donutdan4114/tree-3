# Several counters on one root

[The later comparison](NestBound.md) raises the lower endpoint from VectorClock and retains the upper endpoint from ShiftClock. The formulas below record the earlier result.

**Lean verifies the path and star construction and a stronger global lower bound.** This extends the [single leaf countdown](Graft.md). The alternative using the weak tail as an alphabet remains a paper proposal. See [the quantitative comparison](#the-verified-comparison).

Use the notation and actual starting allowance of [Graft](Graft.md), including the two unary parents above each tag. Write $a=|A|$, $N=w(x)$ and $L=G(10)$ in this note. Start after the preliminary play at allowance $6a+10$. The following rows precede all the original $N$ rows.

## A finite bad list as a set of counters

Use any finite bad sequence of trees $B_1,\ldots,B_d$ avoiding $A$, so $A$ does not fit any $B_i$. To the original children of $A$ add a fixed leaf and $c_i$ copies of $B_i$ for each $i$. The tag contains $A$ properly and each child avoids $A$. As in [GraftTag](TreeThree/GraftTag.lean) the forks miss every padded tag, and any match between two tags must align their roots after stripping the padding.

Compare two vectors in decreasing lexicographic order. At the first coordinate $i$ where they differ, count children containing $B_i$. Original children, the fixed leaf and all earlier coordinates make identical contributions. The later coordinates contribute zero by badness. There are strictly more copies of $B_i$ in the source. This excludes an injection even if every later coordinate is reset arbitrarily high.

Define $J_0(z)=G(z)$ and $J_{d+1}(z)=J_d^{[z]}(z)$. With no coordinates remaining, play one Pair row at allowance $3z+7$, then update the input to $G(z)$. At positive depth, count the first coordinate down from $z-1$ to zero. For each value run the remaining coordinates from the current input, then use their output as the next input. Induction gives $J_d(z)$ and strictly decreasing vectors. Each coordinate at the time of a row is smaller than the current input, since the input can only increase.

The [Pair construction](TreeThree/GuardPair.lean) at $3z+7$ gives $w^{[w(z)]}(z)=w(G(z))$ moves for $z\ge10$. Retain this last weak call when paying for several counters.

### Using the optimal weak tail

**Draft only.**

First play one row with tag $H(V_1,0)$ at input 10. Its starting charge is at most $4a+41$. Then use $V_2,\ldots,V_{N-1}$ as the $d=N-2$ letters. The marker $V_1$ misses all these trees, hence it also misses a leaf. Counting children containing $V_1$ excludes any match from the seed row into the vectors.

Let $C=4+N(a+N)$. We have $L\ge C$. Indeed $w(10)\ge w(3)>a$, so $w^{[2]}(10)\ge N$, and two more calls give at least $N^4$ by [Band.reserve](TreeThree/BandRank.lean). There are more than four calls in $G(10)$. Thus the seed earns $w(L)\ge L^2\ge CL$.

For $z\ge L$ maintain allowance at least $3a+9+Cz$. Since each letter has size at most $a+N$, the padded row needs at most $3a+11+3z+N(a+N)z$, within that allowance. A row earns at least $G(z)^2\ge C G(z)$. Thus the full list would give $J_{N-2}(L)$ before returning to the original rows.

## Changing the number of counters

Choose a marker $B$ of size three fitting $A$. If $A$ contains a fork, take the fork and use paths as the new list of letters. Otherwise $A$ is a path by [RayShape.pathOf](TreeThree/RayCode.lean). Use the three-vertex path as marker and stars as the letters. In either case neither $B$ nor $A$ fits any letter. The marker itself avoids $A$ by size.

Fix $1\le k\le a-10$. Start with one Pair row at input 10, adding $k$ copies of $B$ to the children of $A$ and no extra leaf. Its charge is $3a+40+3k\le6a+10$. Now run phases with $r=k-1,\ldots,0$ copies of $B$. In each phase add a fixed leaf and a vector as above. The number of children containing $B$ separates the seed and all phases, because no letter or fixed leaf contains $B$.

Start the first phase at input $L$. At the start of each phase set $d$ equal to the current input. Use the chosen paths or stars of sizes $d,d-1,\ldots,1$ in that order. At later inputs $z$ in that phase, $d\le z$. The charge for a padded row is at most

$$
3a+11+3r+3z+d^2z \le 3a+9+3k+(4+z^2)z.
$$

The seed and each subsequent row earn at least $w(u)\ge 2^u\ge (4+u^2)u$ at the updated input $u=G(z)\ge16$, by [Spine.weakExp](TreeThree/SpineGap.lean) and elementary induction. The starting allowance covers the fixed term $3a+9+3k$. This maintains the budget even when the dimension resets to the preceding output. With $K(z)=J_z(z)$ the verified input before the original rows is $K^{[k]}(L)$. This is a recurrence with specified iteration rules. No identification with an external ordinal hierarchy is assumed.

## The verified comparison

Use $x=281474976710652$, $a=x+1$, $N=w(x)$, $t=844424930131967$ and $k=a-10=281474976710643$. We have $t=3x+11$ and $t+1+w(3)=3a+40+3k$. Thus both the preliminary play and the seed row fit exactly. [VectorTag](TreeThree/VectorTag.lean) checks the counting argument and [VectorRun](TreeThree/VectorRun.lean) preserves an allowance of at least $3a+9+3k+w(z)$ for the vectors. [VectorPlay.actual](TreeThree/VectorPlay.lean) verifies a Three play of length at least $4\ell+6$, where

$$\ell=G^{[N]}(K^{[k]}(L)),\qquad r(z)=w^{[w(z)]}(z),\qquad b=w(r(r(\ell))).$$

Let $b_0,L_0$ be the reserve and lower endpoint from [the single countdown](Graft.md). [VectorGrowth.seedTags](TreeThree/VectorGrowth.lean) gives $L=G(10)\ge N+5$. Already $J_2(L)$ covers $b_0$. Its first $L-1$ applications of $J_1$ cover the old $N-1$ countdowns from 10. The last has enough input to run the $N$ original rows and five more calls of $G$, which cover the remaining terms of the old reserve. Since $K(L)\ge J_2(L)$, this leaves $k-1$ entire phases. [VectorWidth.firstPhase and surplus](TreeThree/VectorWidth.lean) check the inequalities.

For the same endgame score $S$ and upper endpoint $U$ as before, the new rounded lower endpoint $L_*$ satisfies

$$K^{[281474976710642]}(b_0)<b,\qquad S^{[b]}(L_0)<L_*\le\mathrm{TREE}(3)\le U.$$

[VectorClock.separation](comparison/VectorClock.lean) applies the same [two-candidate comparison](Graft.md#why-the-gain-survives-the-endgame) with this larger reserve. The proof covers both the old local construction and all the old simulation inputs. The quantities still involve unevaluated weak tree functions. The construction gives no optimality claim for the opening.

[Review of the construction](PRIOR_ART.md#several-counters-on-one-root) · [Review of the quantitative comparison](PRIOR_ART.md#the-variable-dimension-comparison)
