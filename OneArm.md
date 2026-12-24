# One exceptional arm

**Verified in Lean, 24 December 2026 UTC.** The [earlier result](BinaryDelay.md) handles an entirely binary triple. Here the other two arms are arbitrary. See the [application to large stars](Balance.md) and [review and sources](PRIOR_ART.md#mixed-residuals).

[Membership theorem](TreeThree/OneArm.lean) · [Reordering](TreeThree/MixOrder.lean) · [Grouping two arms](TreeThree/MixPair.lean) · [Copies](TreeThree/MixReplay.lean) · [Mixed replay](TreeThree/MixCode.lean)

Use the same uncapped Three game, $t\ge42$, $b\ge64$, $K\ge t$, $C=(b+2)^{8b}$ and $C(K+2)\le L$ with $L$ from [BinaryDelay](BinaryDelay.md#a-stronger-threshold). **Every** optimal play has the following properties.

* Every arm in the first $K-t$ moves is either nonbinary or larger than $b$.
* Every eligible triple costing at most $K$ with **at least one** binary arm of size at most $b$ occurs up to mutual embedding.

Take $K=b=H$ to include the original horizon itself. The smaller explicit tower of [BinaryDelay.atStart](TreeThree/BinaryDelay.lean) is then also covered. For a fixed $b$ one can instead take $K=\lfloor L/C\rfloor-2$ when this meets the starting condition.

## The two possible reasons a match fails

Suppose a move $X=(B,I,J)$ with such a binary arm $B$ occurs at allowance $s-1<K$. Write $P=F_I(J)$ and $D=F_P(P)$. Every later triple $Y$ is in one of two cases.

1. Some arm $T$ avoids $B$. Call the others $U,V$.
2. All arms contain $B$. At least two arms $U,V$ avoid $P$. Otherwise $I,J$ can use two distinct arms containing $P$, leaving a third for $B$. Call the remaining arm $W$.

Fix the choices once per move. Write $A$ for the three-leaf star. Use the same preliminary play as [before](BinaryDelay.md#why-discarding-the-prefix-helps). Its arms are all forks $F_A(Z)$, hence contain $A$ and are larger than $A$. For each later move use the following triples, adding $j=C-1,\ldots,0$ unary parents above **both** of the last two arms.

| Case | First arm | Second arm | Third arm |
|---|---|---|---|
| 1 | $F_{\rm leaf}(c(T))$ | $F_A(U)$ | $F_A(V)$ |
| 2 | $A$ | $F_A(R)$ | $F_A(F_D(W))$ |

Here $c$ is the [binary compiler](src/BinaryNative.lean) for avoiders of $B$. The root of $R$ has children $P,U,V$.

## Why this reflects comparisons

A fork containing $A$ cannot enter a binary arm, nor can $F_A(Z)$ enter $A$ by size. Thus the preliminary play misses both types. In a comparison between later moves both guarded arms must go to guarded arms, and their payloads compare after stripping unary parents and cancelling the guard. The first arms must also compare, so the types agree. Indeed, the first code in case 1 has at least five vertices and is binary. Within case 1, cancellation of the leaf and reflection of $c$ suffice.

Within case 2, $R$ cannot dive into $P$ by size, or into $U',V'$ by avoidance of $P$. At aligned roots the $P$ child must take $P$, leaving $U,V$ to match $U',V'$ in some order. Also $D$ cannot enter $R'$ since a dive fails for the same reasons and only one child can take $P$. Therefore $F_D(W)$ must take $F_D(W')$, giving $W\le W'$. Every comparison between groups would contradict the original play. Within each group the sizes decrease.

## Budget and insertion

At allowance $r=s+i$ in the original suffix, case 1 costs at most $Cr+12+2j$. Case 2 costs exactly the old cost plus $3|P|+17+2j$, at most $4r+17+2j$ since $|P|\le s$. Both are at most $Cr+2C+15$ since $C\ge4$. The first group fits at $t+L$, since $s\le K$ and $t\ge42$. Each group pays for the next. The preliminary play is longer than the discarded prefix, contradicting optimality.

The property of having such an arm is downward closed by bijective matching. At the cut after $K-t$ moves, all the claimed shapes are therefore live and affordable. [Insertion](TreeThree/Insertion.lean) forces their presence.

A larger four-child guard also works with three more vertices of preliminary overhead. The same three-leaf star can serve as both guard and second marker because every preliminary arm properly contains it.
