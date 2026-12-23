# A replay that chooses its own level

Let $P$ be the **entire [SafeBoost](SafeBoost.md) lower bound**, including the final one-colour sequence. The new construction uses $P$ as a level in a hierarchy of functions. It takes the function at that level and applies it $P$ times, starting at $P$. [BoostNext.growth](TreeThree/BoostNext.lean) proves that even this result lies below the new guarantee.

$$
P < J_P^{[P]}(P) \le V(d) < C < C+w(C) \le \mathrm{TREE}(3).
$$

The first level already reproduces the earlier replay with 16 extra vertices instead of 19. The larger improvement comes from allowing the level to increase during a single replay. At each move, a separate game on one branch earns enough turns to play at a higher level on the next move.

Lean has checked the lower bound and comparisons. These compare constructions in this repository. Exact evaluation, optimality and literature priority remain open.

## The functions and the bound

Write $w(x)$ for the maximum length of a one-colour game starting at turn $x+1$. Write $f^{[m]}(x)$ for $m$ applications of $f$ to $x$, with zero applications returning $x$. The fixed seed is $n=H-7$, where $H$ is `HighFan.count`. [SafeSeed](TreeThree/SafeSeed.lean) supplies a sequence of at least $n$ terms starting at turn 8. We have $n\ge249$.

For every natural number $h$, define

$$
J_0(m)=w^{[m]}(1),\qquad
p_h(x)=J_h^{[x]}(n),\qquad
J_{h+1}(m)=p_h^{[m]}(0).
$$

One $J_{h+1}$ replay of a sequence of length $m$ uses $m$ blocks from level $h$. The input to a block determines how often the level-$h$ replay runs. Each block sets the input to the next. In particular $J_1$ is exactly the [Safe](Safe.md) function `SafeGrowth.jump n`.

The diagonal replay varies the level itself. Define

$$
f(h)=J_h(n),\qquad j(m)=f^{[m]}(0),\qquad V(d)=j^{[d]}(n).
$$

Use the same opening as [SafeBoost](SafeBoost.md), with a side game of length at least $K$, where $K$ is `SafeBoost.credit`. A fresh Safe game is available at turn $15+K$. The diagonal replay needs 29 extra vertices of initial allowance. Thus

$$
d=\left\lfloor\frac{7+K}{29}\right\rfloor,\qquad
C=14+K+V(d).
$$

[BoostNext.both](TreeThree/BoostNext.lean) obtains this estimate after either fourth move, the fork $01(1,1)$ or the path $0111$. The code gives $C+1\le W$ for the first available turn after a maximum blue-containing sequence. A one-colour game can then follow, giving $C+w(C)$ moves in total. The formula remains symbolic in $w$.

## Keeping the different games separate

Write $G$ for a green root with the indicated children, $0$ for blue and $1$ for green. A [Safe](TreeThree/DGoal.lean) tree contains blue and avoids $00$, $0(1,1)$ and both fourth moves. A [Low](TreeThree/SafeLow.lean) tree additionally avoids the tag $\tau=011$. Throughout, embeddings preserve labels, distinct vertices and lowest common ancestors. The root can move down and children are unordered.

For each source term $X$, hold $X$ fixed while playing a sequence of side trees $A$. Combine them into boxes $B(X,A)$. Two implications suffice.

* If $B(X,A)$ embeds in $B(Y,A')$, then $X$ embeds in $Y$. This excludes comparisons between different blocks.
* If the first components are identical, such a comparison also forces $A$ to embed in $A'$. This excludes comparisons inside a block.

The [general replay lemma](TreeThree/BoostNextScheme.lean) handles both implications and the size budget. If the side game begins at allowance $s(x)$ and has $L$ terms, then the next block can use input $x'$ provided $s(x')+1\le s(x)+L$. The one extra vertex pays for the next source turn. Requiring $L\ge x'$ also guarantees the final length estimate.

### Markers at finite levels

Put $r_h=2h+1$. Let $Q_h=G(\tau^{r_h})$, where a superscript inside a list of children means repeated copies. Use the additional fixed pattern

$$
Q=G(G(\tau),G(\tau),G(\tau)).
$$

Level zero is Low. For $h\ge1$, level $h$ consists of Safe trees avoiding both $Q_h$ and $Q$. These families increase with $h$. Low avoids even $\tau$, so the same starting sequence is available at every level.

For a level-$(h+1)$ source and a level-$h$ side game, use

$$
M_h(X)=G(\tau^{r_h},X),\qquad B_h(X,A)=G(M_h(X),A).
$$

[BoostNextBox](TreeThree/BoostNextBox.lean) checks three facts.

1. The marker contains $Q_h$ and cannot enter the side tree. A root match therefore compares the two markers and the two sides. A dive of the whole box into the target marker still compares the markers, and is impossible when $X=Y$ by size.
2. In a comparison of two markers, if $X$ maps into a tag, some source tag must occupy the position of $Y$ by injectivity and equal arity. Thus $X$ embeds in $Y$ by transitivity. A dive into a tag is too large. This is [SafeMark.cancel](TreeThree/SafeMark.lean).
3. The new roots have $2h+2$ and 2 children, fewer than the $2h+3$ needed by $Q_{h+1}$. They also exclude $Q$. The outer root has only two children. At the inner root, each $G(\tau)$ would need the same unique payload position because it is too large for a tag. These checks leave the result in level $h+1$.

At $h=0$ just one tag suffices. [BoostNext.cheap](TreeThree/BoostNextCheap.lean) proves the 16-vertex replay even for an unrestricted Safe source. The extra exclusions are used to continue up the hierarchy.

### Paying for the hierarchy

The additional allowance for one replay is

$$
e_0=3,\qquad e_{h+1}=e_h+8+3r_h+2,\qquad e_h=3h^2+10h+3.
$$

The initial 3 is the one-colour replay from [SafeGrowth](TreeThree/SafeGrowth.lean). At the next level the tags and roots cost $3r_h+2$. Start the side game at turn $8+e_h(x+1)$. This buys $x+1$ replays, giving at least $J_h(p_h(x))$ terms. [BoostNextMath](TreeThree/BoostNextMath.lean) proves $J_h(z)\ge e_hz+1$ for $z\ge20$. Thus the side game pays for the next input $p_h(x)$. The first input is zero.

The same arithmetic proves that one application of $J_{h+1}$ dominates 18 applications of $J_h$ on inputs at least 20. [BoostNext.replay](TreeThree/BoostNextPlay.lean) verifies all finite levels with no fixed ceiling on $h$.

## Making the level itself grow

The point of excluding $Q$ at every finite level is that the **same** marker now separates an arbitrary finite-level side game from a Safe source. Use

$$
G(G(Q,X),A).
$$

The 13 vertices of $Q$ and two green roots cost 15 vertices. [BoostNextTop](TreeThree/BoostNextTop.lean) proves the same two comparison implications as before, including when $X$ and $Q$ swap roles in a matching.

At input $h$ start the side game at $8+2e_h$. Two level-$h$ replays give at least $J_h(J_h(n))$ moves. Set $z=J_h(n)=f(h)$. [BoostNext.paid](TreeThree/BoostNextDiag.lean) establishes

$$
J_h(z)\ge J_0(z)\ge w(z)\ge z^4\ge 2e_z+1.
$$

The [quartic estimate](TreeThree/FanGuardGrowth.lean) applies since $z\ge20$. This pays for the side game at level $z$ in the next block. The first block costs $15+8+2e_0=29$ extra vertices. [BoostNext.global](TreeThree/BoostNextDiagonal.lean) therefore supplies at least $V(d)$ Safe moves from turn $8+29d$.

## Checking the size of the improvement

Let $r=\lfloor(7+K)/19\rfloor$ be the old replay count. The exact benchmark from the previous construction is

$$
C_0=14+K+J_1^{[r]}(n),\qquad P=C_0+w(C_0).
$$

The diagonal replay costs more vertices than $J_1$. [BoostNext.compare](TreeThree/BoostNextDiag.lean) covers that difference by proving $V(i)\ge J_1^{[18i]}(n)$, via the level-two replay. The budget gives $18(d-1)\ge r+2$. The old $J_1^{[r]}(n)$ is already at least $14+K$. One further $J_1$ application covers the old additive term and its one-colour ending, and another gives room to spare. [BoostNext.margin](TreeThree/BoostNextMargin.lean) yields $V(d-1)>P+1$.

In the final diagonal replay, $f(h)\ge h+20$ and $f$ is nondecreasing. Iterating $f$ from zero more than $P+1$ times therefore reaches at least $J_{P+1}(n)$. This already dominates $J_P^{[P]}(P)$. Indeed $J_P(n)\ge P+20$, so by the second update of $p_P$ the iteration count exceeds $P$. The third update suffices to run $J_P$ at least $P$ times after reaching input $P$. See [BoostNext.around](TreeThree/BoostNextMargin.lean) and [BoostNext.benchmarkLe](TreeThree/BoostNext.lean).

A different inequality, `BoostNext.steps`, gives $d\ge2^{H+w(H)}$. Its exponent is the older HighFan guarantee. The comparison with SafeBoost concerns the resulting sequence length, as stated at the top of this guide.

## A possible next step

This extension is unproved. Define a sequence of tags $\tau_0=011$ and $\tau_{i+1}=G(G(\tau_i),G(\tau_i),G(\tau_i))$. Thus $\tau_1=Q$. Restrict the source of the diagonal replay to Safe trees avoiding $\tau_2$. Since $\tau_2$ has three children, it cannot match either new binary root. The side trees avoid $Q$, and $Q$ itself is too small to contain $\tau_2$. This suggests the diagonal replay could preserve the new restriction. It could then serve as level zero for another hierarchy with $Q$ as the tag. A general proof would have to verify preservation at every level, budget for the increasing tag sizes and compare the result with the bound above.

## Reproduction

Run `. ./env.sh` and `LEAN_NUM_THREADS=2 lake build TreeThree.BoostNext`. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for `play`, `both`, `colour`, `lower`, `steps`, `growth` and `comparison`.
