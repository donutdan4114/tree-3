# A second diagonal for the TREE(3) lower bound

> The [new hierarchy](Hyper.md) extends this construction through level three and beyond using different markers. The specific 97-vertex proposal at the end of this note remains open.

Let $P$ be the **full direct guarantee from [BoostNext](BoostNext.md)**, including its one-colour ending. The new hierarchy starts with a one-colour replay. Its **first** step already recovers the entire diagonal replay in BoostNext. At step $P$, apply that step's function $P$ times starting at $P$. Even this is below the new direct guarantee.

$$
 P < A_P^{[P]}(P) \le V(d) < C < C+w(C) \le \mathrm{TREE}(3).
$$

Lean proves this in [DiagonalNext.growth](TreeThree/DiagonalNext.lean). The projected lower endpoint for the final score also rises strictly, by [DiagonalNext.strictScore](TreeThree/DiagonalNextWindow.lean). These are two separate comparisons within this repository. They leave the exact value and the question of literature priority open.

## What the two diagonals do

Write $w(x)$ for the maximum length of a one-colour bad sequence starting at turn $x+1$. Write $f^{[m]}(x)$ for $m$ applications of $f$ starting at $x$. Each replay takes a sequence and produces a longer one with a higher starting allowance. The output length becomes available as extra time for later moves.

The seed $n$ is `SafeBound.base`, seven less than `HighFan.count`, and $n\ge249$. Use the opening credit $K$ defined by `SafeBoost.credit` in [SafeBoost](SafeBoost.md). A Low sequence of length at least $n$ is available at turn 8 by [SafeSeed](TreeThree/SafeSeed.lean).

Start with $A_0(m)=w^{[m]}(1)$. Given a function $A_r$, build a new row of functions indexed by $h$.

$$
 J_{r,0}=A_r,\qquad
 p_{r,h}(x)=J_{r,h}^{[x]}(n),\qquad
 J_{r,h+1}(m)=p_{r,h}^{[m]}(0).
$$

For a source of length $m$, each of the $m$ moves has its own side sequence. The current value $x$ determines how many repetitions of the previous level to use in that side sequence.

The first diagonal varies $h$ from one side sequence to the next. It supplies the starting function for the following row.

$$
 f_r(h)=J_{r,h}(n),\qquad
 A_{r+1}(m)=f_r^{[m]}(0).
$$

In particular $A_1$ equals `BoostNext.jump n` by [DiagonalNext.old](TreeThree/DiagonalNextMath.lean). The second diagonal varies the row itself.

$$
 q(r)=A_r(n),\qquad S(m)=q^{[m]}(0),\qquad V(d)=S^{[d]}(n).
$$

These functions appear in Lean as `level`, `family`, `super` and `value`. Their definitions still depend on the one-colour maximum $w$. The proof establishes inequalities symbolically.

The [opening](TreeThree/T5Wide.lean) leaves a fresh Safe game at turn $15+K$ after either of the fourth moves $01(1,1)$ and $0111$. One $S$ replay needs 69 extra vertices of starting allowance. Consequently

$$
 d=\left\lfloor\frac{7+K}{69}\right\rfloor,\qquad C=14+K+V(d).
$$

[DiagonalNext.both, colour and lower](TreeThree/DiagonalNext.lean) give $C+1\le W$, where $W$ is the turn after the longest colour block, followed by the bound $C+w(C)\le\mathrm{TREE}(3)$.

## How the tree markers work

All comparisons allow a moving root and unordered children. They preserve labels and lowest common ancestors and are injective. As in [BoostNext](BoostNext.md), Safe means a blue-containing tree avoiding $00$, $0(1,1)$, $01(1,1)$ and $0111$. Low additionally excludes the path $011$. Write $G$ for a green root and $D_k(T)$ for a green root with $k$ copies of $T$ attached.

Use these markers, formalized in [DiagonalNextBox](TreeThree/DiagonalNextBox.lean).

$$
 T_0=011,\qquad T_{i+1}=D_3(D_1(T_i)),\qquad H=D_4(T_0),\qquad R=D_4(H).
$$

A box with tag $T$ and multiplicity $a$ is $G(G(T,\ldots,T,X),B)$, with $a$ copies of $T$. The side tree $B$ avoids $D_a(T)$. Thus the inner frame cannot enter the side. A comparison of boxes forces a comparison of source trees $X$, and when the sources agree it forces a comparison of the side trees. The proof checks permutations and dives explicitly. For instance, if a source payload maps into a tag in a root match of frames, equal arity forces some other tag to map into the target payload. Transitivity then compares the two payloads.

The important new point is keeping the next marker absent through arbitrarily many such operations.

* No $T_i$ contains $H$. Every root added in the marker sequence has arity at most three.
* A box using $T_i$ preserves avoidance of $R$ provided both inputs avoid $R$. Its binary root cannot match four arms. At the inner frame, any copy of $H$ would have to enter the sole payload position, which cannot take two distinct arms of a root match.
* The same argument with $D_1(T_i)$ in place of $H$ preserves avoidance of $T_{i+1}$, since $D_1(T_i)$ is larger than $T_i$.

[DiagonalNextLayer](TreeThree/DiagonalNextLayer.lean) defines layer $i$ by Safe and exclusion of both $R$ and $T_i$. Layer zero equals Low. All layers contain Low, so they share the seed at turn 8.

Row $r$ starts in layer $2r$. At positive height $h$ its game consists of layer $2r+1$ trees avoiding $D_{2h+1}(T_{2r})$. For the next height use a box with $2h+1$ copies of $T_{2r}$. Its two new roots have arities $2h+2$ and 2, below $2h+3$.

To diagonalize the row use one copy of $T_{2r+1}$ and allow a source in layer $2r+2$. This shift matters. Reusing layer $2r+1$ for the source would fail because the box contains its tag. The new box stays in layer $2r+2$, so the diagonal can be used again as the base of the next row. The second diagonal finally uses one copy of $R$ with an arbitrary Safe source. Every side game still avoids $R$.

## Paying for the variable marker sizes

The allowance proved in [DiagonalNextCost](TreeThree/DiagonalNextCost.lean) for one $J_{r,h}$ replay is

$$
 e(r,h)=100^r(3h^2+10h+3).
$$

This is an upper estimate on the needed extra starting allowance. The tag sizes obey $|T_{i+1}|=3|T_i|+4$, giving $|T_{2r}|\le3\cdot100^r$ and $|T_{2r+1}|\le13\cdot100^r$. The allowances cover the physical costs

$$
 \begin{aligned}
 e(r,h+1)&\ge e(r,h)+8+(2h+1)|T_{2r}|+2,\\
 e(r+1,0)&\ge 2e(r,0)+8+|T_{2r+1}|+2.
 \end{aligned}
$$

For side allowance $s(x)$, the [replay lemma](TreeThree/BoostNextScheme.lean) requires a length $L$ with $L\ge x'$ and $s(x')+1\le s(x)+L$. The extra turn covers advancement of the source. [DiagonalNextPlay](TreeThree/DiagonalNextPlay.lean) verifies all three uses.

| Operation | Side allowance $s(x)$ | Next input $z=x'$ | Guaranteed side length |
| --- | --- | --- | --- |
| Increase height | $8+e(r,h)(x+1)$ | $p_{r,h}(x)$ | $J_{r,h}(z)\ge e(r,h)z+1$ |
| Increase row | $8+2e(r,x)$ | $J_{r,x}(n)$ | $J_{r,x}(z)\ge2e(r,z)+1$ |
| Vary row | $8+2e(x,0)$ | $A_x(n)$ | $A_x(z)\ge2e(z,0)+1$ |

All next inputs are at least 20. The first inequality uses domination of 18 iterations of the preceding function at each height. The same domination across rows implies $A_r(z)\ge100^r A_0(z)$. The second inequality then follows from the earlier quadratic cost bound against $w(z)$. The third requires exponential growth in $z$ to cover $6\cdot100^z+1$. Lean bounds this by $A_0(z)$ using $7z+3\le 2^{z-1}$ and [Spine.weakExp](TreeThree/SpineGap.lean).

The final tag has $|H|=13$ and $|R|=53$. The initial input zero costs $53+2+8+2e(0,0)=69$. [DiagonalNext.global](TreeThree/DiagonalNextPlay.lean) yields $V(d)$ Safe moves at turn $8+69d$.

## Comparing guarantees

Let $b=\lfloor(7+K)/29\rfloor$. The old direct guarantee is $P=C_0+w(C_0)$ with $C_0=14+K+A_1^{[b]}(n)$. [DiagonalNextMargin](TreeThree/DiagonalNextMargin.lean) proves $V(i)\ge A_1^{[18i]}(n)$. Since $18(d-1)\ge b+2$, the penultimate result already exceeds $P+1$. The remaining application of $S$ reaches at least $A_{P+1}(n)$, which dominates $J_{P,1}(n)$ and hence $A_P^{[P]}(P)$. The key is $A_P(n)\ge P+20$. By the third application of $p_{P,0}$ starting at zero, there are enough repetitions to run $A_P$ at least $P$ more times after reaching input $P$.

For the phase projections [DiagonalNextMarker](TreeThree/DiagonalNextMarker.lean) separately bounds `MarkerBound.floor` by $P$, by charging each of its constructions to an earlier one-colour allowance. This absorbs the extra marker term in the previous middle-phase estimate. [DiagonalNextWindow](TreeThree/DiagonalNextWindow.lean) gives

$$
 W_* = C+1,\qquad v_*=\max(\operatorname{ternary}(W_*),W_*+w(W_*-4)),
$$

$$
 u_*=\max(u_{\rm old},\operatorname{floorAt}(C),\operatorname{binary}(v_*)).
$$

Here $u_{\rm old}$ is `BoostWindow.uLow`. The three lower endpoints rise strictly. The proof also gives $C+w(C)\le\operatorname{score}(u_*)\le\mathrm{TREE}(3)$ and $\operatorname{score}(u_{\rm old})<\operatorname{score}(u_*)$. The upper endpoints are unchanged.

## Verification and limits

Run `. ./env.sh` then `LEAN_NUM_THREADS=2 lake build TreeThree.DiagonalNextWindow`. The displayed axiom checks for `growth`, `comparison`, `strictScore` and `bounds` give only `propext`, `Classical.choice` and `Quot.sound`.

No optimality of the coefficients or the 69-vertex allowance is claimed.

## Possible third diagonal, unproved

A candidate extension uses $U_0=011$, $R_a=D_4(D_4(U_a))$ and $U_{a+1}=D_3(R_a)$. Repeat the present construction with $U_a$ as its starting tag, preserving the additional exclusion $R_*=D_5(D_5(U_0))$ throughout. The replay with $R_a$ would have a source excluding both $U_{a+1}$ and $R_*$. Its side already excludes $R_a$, and both added roots are binary. This suggests its output could serve as the starting sequence for the next hierarchy with tag $U_{a+1}$.

The sizes satisfy $|U_{a+1}|=16+48|U_a|$, suggesting an allowance $100^{a+r}(3h^2+10h+3)$ inside each row. The final replay would vary $a$ using the 81-vertex tag $R_*$ at an initial cost of $81+2+8+6=97$. This needs a uniform proof that all the intervening games respect the extra exclusion, plus cost and comparison proofs for the larger hierarchy. None of these proposed third-diagonal results are claimed here.
