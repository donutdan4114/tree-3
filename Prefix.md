# A longer play before the three-branch rows

The first unresolved block of uppercase TREE(3) has room for a second copy of the entire one-colour game at offset three. This copy goes **inside** the three-branch block. It is part of a construction. Only the earlier copy beginning at turn twelve is known to be compulsory.

[Lean construction](TreeThree/GuardPrefix.lean) · [Remaining stages](TreeThree/PrefixWidth.lean) · [Combined lower bound](comparison/Prefix.lean) · [Prior work](PRIOR_ART.md#three-forks-before-two)

## What changes in the full bound

Write $S$ for the [endgame score](TreeThree/Bracket.lean), $L_0,U$ for the [previous combined endpoints](Fresh.md) at [d939f6c](https://github.com/donutdan4114/tree-3/commit/d939f6cb1c5d9bf58b829b35b58bffab4b1985f9), and $b_0$ for the previous reserve GuardWidth.bank. Brackets in exponents indicate iteration. The new result is

$$
G^{[7]}(b_0)<b,\qquad
L_0 \le S^{[b]}(L_0)< L \le \mathrm{TREE}(3) \le U .
$$

[Prefix.separation and interval](comparison/Prefix.lean) give the strict improvement on the left after the final rounding. The upper bound is unchanged. The functions use large, unevaluated values of the weak tree function, so this does not determine the exact answer or the distance to it.

## Three forks before two

Let $w(x)$ count an optimal play on nonempty rooted unlabelled trees with allowance $x+1+i$ at zero-based move $i$. Siblings are unordered. Embeddings are injective and preserve meets, and roots may move. In Three the objects are unordered triples of these trees with at least three vertices in **each** arm. The total allowance is $t+i$. An earlier triple cannot match a later one by any permutation of the arms. Denote its maximum length by $Q(t)$. Define

$$
G(z)=w^{[w(z)-1]}(z),\qquad r(z)=w^{[w(z)]}(z).
$$

Take the first tree $A$ of an optimum for $w(x)$. It has size $x+1$, since otherwise adding a unary parent over it and playing that larger tree first would improve the optimum. The same insertion with one more initial vertex gives $w(x+1)\ge w(x)+1$.

For a tree $V$ write $F_A(V)$ for a new root with children $A,V$. By [fork cancellation](TreeThree/GuardPair.lean), $F_A(V)\le F_A(W)$ implies $V\le W$. The root can move down into $W$, in which case $V$ also fits there. The whole fork is too large to go into $A$. At the root the only difficult matching sends $V$ into $A$ and $A$ into $W$, which again gives the conclusion.

1. Start with **any** bad sequence of triples at allowance $s+i$ whose arms may be as small as a singleton. Replace every arm $V$ by $F_A(V)$. Each arm now has at least three vertices. Matches reflect back to matches, and each move costs exactly $3x+6$ extra.
2. Continue with [all the old guarded rows](TreeThree/GuardTriplePlay.lean), using as tags $T$ every tree in the sequence for $w(x)$, including $A$ itself. In these rows only two arms are forks. The third is $T$ with two unary parents.
3. A match from the preliminary play would put a fork inside the third arm. Its root must branch, so it must enter $T$. For $T=A$ this fails by size. For every later tag this would imply $A\le T$, contradicting the original bad sequence.

In particular [GuardPrefix.prepend](TreeThree/GuardPrefix.lean) gives
$$
Q(t)\ge p+4G^{[w(x)]}(y)+6
$$
for any such preliminary play of length $p$, provided $t\ge3x+6+s$, $t+p\ge3x+3y+13$ and $y\ge10$.

## Spending exactly five vertices

Use $s=5$. The first triple consists of two paths on two vertices and one singleton. Then play two singletons beside each successive tree in a complete game for $w(3)$. That game begins with four vertices, just when six are available. Its moves have at most one nonsingleton, so the first triple cannot enter them. The varying arm must embed into its later counterpart or be a singleton itself. This gives $p=1+w(3)=844424930131961$.

| Quantity | Value |
| --- | ---: |
| $t$, actual triple allowance | 844,424,930,131,967 |
| $x$, offset of the tag game | 281,474,976,710,652 |
| $y=x+1$, input to the first row | 281,474,976,710,653 |
| $3x+6+5$ | 844,424,930,131,967 |
| $3x+3y+13=t+p$ | 1,688,849,860,263,928 |

Both initial budgets are tight. The tag offset has increased by 12 and the starting input has risen from 11 to $x+1$. Hence for $\ell=G^{[w(x)]}(y)$ and the previous $\ell_0$ we have $\ell\ge G^{[12]}(\ell_0)$ by monotonicity. This concerns the number of guaranteed iterations. It does not add twelve to the number of vertices allowed by the rules.

## From the block to the final score

As in [the earlier calculation](Fresh.md#fitting-a-longer-play-into-the-first-unresolved-block), put $b=w(r(r(\ell)))$. Two Pair stages and the remaining one-colour games guarantee $64b\le v$ for the actual width $v$. At all inputs used here $w(z)\le G(z)$, so $r(z)=w(G(z))\le G^{[2]}(z)$. Thus $b_0\le G^{[5]}(\ell_0)$, leaving $G^{[7]}(b_0)\le\ell<b$. Also $64b_0\le b$. See [PrefixWidth.surplus and reserve](TreeThree/PrefixWidth.lean).

Let $e_0$ denote Fresh.base. Use $4b$ additional WidthBoost.jump applications on GuardWidth.extend to get $A$. Take
$$
K=\left\lfloor(10+60b-1010410)/2133\right\rfloor,\qquad
C=\max_{1\le z\le K}\mathrm{Cube.gain}(z),\qquad
e=\max(A,e_0+4b,5+60b+C).
$$
The new range for $C$ contains the old one. No monotonicity in the input of the transfinite hierarchy is required. Every such simulation fits in the actual two-branch allowance. The local jump calculation pays for $A$ and the previous local candidates augmented by $4b$. The bound $64b\le v$ covers the additive terms of the previous simulation candidates as well. [Prefix.early](comparison/Prefix.lean) checks the maximum against the actual input to the finishing games.

Finally set $L=S(\mathrm{last}(\mathrm{finish}(e))+1)$ using [PhaseBudget.finish](TreeThree/PhaseBudget.lean) and [Bracket.last](TreeThree/Bracket.lean). The strict inequality for the finishing input and the score identity give $L\le\mathrm{TREE}(3)$. The [rounding lemma](TreeThree/ScoreRun.lean) converts $4b$ extra units into $b$ iterations on the old score. This proves the displayed gap even if the old maximum came from a different construction.

## What remains open

The construction neither forces this opening nor evaluates $Q(t)$. In particular it makes no assumption that the best opening in a capped game remains best in the real one. The unwrapped preliminary shapes occur in [TreeBounds §12](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=31) after removing a common singleton. [Phyrion1343](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/StarSeed.lean#L96-L240) uses a related three-arm barrier. The [review](PRIOR_ART.md#three-forks-before-two) gives the overlaps and limits.
