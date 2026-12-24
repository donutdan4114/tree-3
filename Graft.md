# Resetting a leaf count in the first unresolved block

**Lean verifies a strictly larger lower bound for uppercase TREE(3).** The [previous construction](Prefix.md) ran a full two-branch game for each tree in a one-colour game. We can now use that list twice. The first time through, each change of tree lets us restart a countdown with a larger number of leaves. Every tick buys another full two-branch game. The second time through, all the previous games still fit.

The upper bound is unchanged. This construction does not identify the first triple in an optimal play or determine the answer.

[Tag lemma](TreeThree/GraftTag.lean) · [Play](TreeThree/GraftRows.lean) · [Reserve](TreeThree/GraftWidth.lean) · [Global interval](comparison/GraftClock.lean) · [Antecedents and review](PRIOR_ART.md#resetting-the-leaves)

## What Lean proves

Write $S$ for the [endgame score](TreeThree/Bracket.lean), $L_0,U$ for the previous bounds at [ac7ac78](https://github.com/donutdan4114/tree-3/commit/ac7ac78607d3559bb50ef8a4129a151bf32468de), and $b_0$ for the previous reserve. Let $w(x)$ be the maximum length of a one-colour bad sequence starting at allowance $x+1$, with one more vertex available per move. Superscripts in brackets denote iteration.

$$
x=281474976710652,\qquad N=w(x),\qquad
G(z)=w^{[w(z)-1]}(z),\qquad J(z)=G^{[z]}(z).
$$

The new reserve $b$ and lower bound $L$ satisfy

$$
J^{[N-3]}(b_0)<b,\qquad
L_0\le S^{[b]}(L_0)<L\le\mathrm{TREE}(3)\le U.
$$

See [GraftClock.interval and separation](comparison/GraftClock.lean). The expressions still use unevaluated weak tree functions. This comparison gives no estimate of the distance to the answer.

## Which trees can be used twice?

In [Three](Counting.md) play unordered triples of rooted unlabelled trees, each arm of size at least three. Match arms by a permutation. Embeddings preserve distinctness and meets, with moving roots. A move may never embed into a later move. The allowance for total arm size is $t+i$ at zero-based move $i$, with $t=844424930131967$ here. Pair replaces one of the three arms by a singleton.

Set $a=x+1$. Take an optimal sequence $A,V_1,\ldots,V_{N-1}$ for $w(x)$. Its first tree has size $a$ by [insertion](TreeThree/GuardPrefix.lean). Thus $|V_i|\le a+i$, and $A$ never fits $V_i$. The previous construction starts with $p=1+w(3)=844424930131961$ moves, each with three forks $F_A(U)$ whose children are $A,U$. The next allowance is $t+p=6a+10$.

Form $H(V,k)$ by attaching $V$ and $k$ leaves as new children **at the root of** $A$. A row plays a complete Pair game. Replace its singleton by $H(V,k)$ with two unary parents above it, and its other two arms $U$ by $F_A(U)$. Finish with the previous rows using the entire original sequence, including $A$, as tags in place of $H$.

Three facts make the new rows legal.

1. **The forks always miss the tag.** Each child of $H$ avoids $A$. This follows by size for the old children and leaves, and by badness for $V$. After diving through the two unary parents, the fork would have to place $A$ inside a child of $H$, even if its own root moved again.
2. **A tag match forces both $V\le W$ and $k\le j$.** Strip the two unary parents from a proposed embedding of $H(V,k)$ into $H(W,j)$ with padding. A dive would put $A$ inside a child of the target. Alignment at the root forces $k\le j$ by degree. If $V$ missed $W$, it would also miss a leaf. Count children containing $V$. The old children contribute equally, but the source has one more qualifying child than the target. This contradicts injectivity.
3. **The earlier construction can follow.** The new tag before padding strictly contains $A$, so it misses $A$ and all later original tags. Within a row, cancellation of the common fork child reflects the matching back to the original Pair game. [GuardTriple.reflectBarrier](TreeThree/GuardTriple.lean) isolates the condition needed on the padded tag.

The second fact lets us raise the leaf count as far as the budget allows when changing from $V_i$ to $V_{i+1}$, because $V_i$ cannot fit $V_{i+1}$.

## Paying for the resets

At input $z\ge10$ use Pair at allowance $3z+7$, which supplies at least $4G(z)+6$ moves by [GuardTriple.funded](TreeThree/GuardTriplePlay.lean). The row can start at $3a+|V_i|+k+3z+10$. This includes both unary parents.

Start a countdown at input $y$ with $k=y-1$, then reduce $k$ by one per row and replace $z$ by $G(z)$. The first row fits at allowance $3a+(a+i)+4y+9$. Each row earns enough moves to pay for the next one. After $y$ rows the last row alone supplied at least $4J(y)+6$ moves. This pays for a fresh countdown for $V_{i+1}$ starting with input $J(y)$. The increase by one in the bound on $|V_{i+1}|$ is included.

For any legal preliminary triple play with nonempty arms and allowance $s$ of length $p$, [GraftRows.bound](TreeThree/GraftRows.lean) requires $x\ge1$, $y\ge10$, $t\ge3x+6+s$ and $t+p\ge4a+4y+10$. Here $s=5$. The verified numerical instance uses $y=10$. The budget permits up to $\lfloor a/2\rfloor$ with these padded tags. The original $N$ rows now start from $J^{[N-1]}(10)$. Put

$$
\ell=G^{[N]}\big(J^{[N-1]}(10)\big).
$$

The resulting Three play has length at least $4\ell+6$.

## Why the gain survives the endgame

With $r(z)=w^{[w(z)]}(z)$, set $b=w(r(r(\ell)))$. As before, the two Pair stages and later one-colour games give $64b\le v$ for the actual width $v$. The old reserve is at most $G^{[5]}(G^{[N]}(a))$. Since $G(10)\ge w(3)>x+5$, we have $J(10)\ge N+5$ by [weakStep](TreeThree/GuardPrefix.lean). Hence $J(J(10))\ge b_0$. This leaves $N-3$ more applications of $J$ before the original rows even begin.

The new comparison uses two candidates. Apply the local width jump $4b$ times to the preceding local construction. Also take the largest simulation output at any affordable input in the [same funded range formula](Prefix.md#from-the-block-to-the-final-score), plus $5+60b$. Let $e$ be the larger candidate. [GraftClock.compact and improves](comparison/GraftClock.lean) prove $e\ge e_0+4b$ for the entire preceding maximum $e_0$. Each prior local candidate is covered by the later jumps. Each prior simulation candidate is covered by range inclusion and the increase in the additive allowance. No monotonicity in the input to the transfinite hierarchy is assumed.

Finally $L=S(\mathrm{last}(\mathrm{finish}(e))+1)$ as [before](Prefix.md#from-the-block-to-the-final-score). The proof checks $e$ against the actual clock and uses [the rounding theorem](TreeThree/ScoreRun.lean) to get the strict inequality above.

[Further directions using several counters](GraftVectors.md) are paper proposals only.
