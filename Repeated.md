# Repeated improvements to both bounds for TREE(3)

This is the previous interval. [The next construction](Trio.md) strictly improves both endpoints. A [separate Lean comparison](Comparison.md) uses the exact hierarchy from the 20 December TreeBounds release.

Let $L$ and $U$ be this project's [previous lower](Pure.md) and [previous upper](Ceiling.md) bounds. Both include the endgame. The new interval is strictly inside the old one. The comparisons below quantify the change. They give no estimate of the fraction of TREE(3) reached by either construction.

## The main comparison

Write $f^{[n]}(x)$ for starting at $x$ and applying $f$ exactly $n$ times. Let $R_0(x)$ be a power tower of $x+1$ twos and define

$$
R_{j+1}(x)=R_j^{[x]}(x),\qquad D(x)=x+R_{4+x}(x).
$$

Put $K=R_0(65537)$, a tower of **65,538 twos**. There is a count $s\ge K$ for which the new lower and upper bounds $L_+,U_+$ satisfy

$$
D^{[s+1]}(L)<L_+\le\mathrm{TREE}(3)\le U_+,
\qquad R_1^{[4L+19]}(U_+)<U.
$$

[**Repeated.comparison**](TreeThree/Repeated.lean) proves this statement. The $L$ in the upper comparison is also the **old lower bound**. Thus the number of times the new upper estimate can grow and still stay below the old one already exceeds the previous guaranteed length of an entire game.

The first step of the comparison gives $D(L)=L+R_{4+L}(L)$. The second gives $D(L)+R_{4+D(L)}(D(L))$. The output replaces $L$ in **both** the level and the input. [Repeated.advance and follow](TreeThree/Repeated.lean) let the proof compare different inputs at each step. The proof does not assume that an expression with a variable replay cost must be monotone.

## An alternative with just arithmetic

The strongest formulas use the function $w(x)$, the maximum length of a one-colour game whose first tree may use $x+1$ vertices. The following separate comparison gives two arithmetic endpoints that avoid $w$. Define

$$
L_{\mathrm{a}}=D^{[K+1]}(K), \qquad U_{\mathrm{a}}=U(4K+20),
$$

where $U(k)$ is defined [below](#the-upper-calculation). Then

$$
L_{\mathrm{a}}<L_+\le\mathrm{TREE}(3)\le U_+\le U_{\mathrm{a}},
\qquad R_1^{[4K+19]}(U_{\mathrm{a}})<U.
$$

[**Repeated.arithmetic**](TreeThree/Repeated.lean) checks these inequalities. The arithmetic upper endpoint uses the existing [four finite recursions](TreeThree/FourInterval.lean) and bounded inversions. These formulas are far beyond feasible numerical evaluation. The comparison with $L$ uses the stronger symbolic version above. No ordering of $L_{\mathrm{a}}$ and $L$ is asserted.

The [comb calculation at allowance eight](TreeThree/CapHeight.lean) gives $4K$ as a next-turn budget. The same plays fit at allowance nine, so $4K\le 9+w(8)$. This proves $K\le L$ and helps establish $K\le s$.

## How the longer play fits

After the [ninth move](Nine.md), let $z$ be the four-vertex pattern that was passed over on turn four. While a tree still contains $z$, it can have a green root with $z$ and several other branches beneath it. Call the number of those other branches the width. The root and $z$ together cost five vertices.

The following schedule constructs a legal history. It need not be the only way to play.

1. Begin with five green leaves beside $z$. Next use two two-vertex green paths and two leaves. Now use three fixed leaves and one variable green tree. This allows $w(3)$ moves.
2. At width three keep two identical green paths, each of length $d+1$ **in vertices**, and vary the remaining green tree. Decrease $d$ from $h=\lfloor(4+w(3))/2\rfloor$ to zero. The two earlier paths cannot both be matched into the sole variable branch of a later stage. The [sequence of games](TreeThree/WidthBoostRows.lean) supplies at least $m=w^{[h+1]}(0)$ moves.
3. Set $s=\lfloor m/8\rfloor$. At width two use a path of $d+1$ vertices. Add $d$ new green parents above the free branch. The cost beyond that branch is $6+2d$. Both earlier branches are too large to fit into a later fixed path, so they would have to share the later free branch. The required matching is injective. Start at $d=2s+1$ and end at zero.
4. The first two width-two stages cover the old lower bound including its final green game. [WidthBoost.equality](TreeThree/WidthBoostBridge.lean) proves that the previous projection onto possible endgame scores gave exactly the direct count. The remaining $2s$ stages fit $s$ pairs, each paying for one application of the rule $J$ below.
5. At width one, a whole smaller game fits on a single side. After the marked part ends, the ordinary unmarked game and its final green game supply the last application of $J$.

[WidthBoost.roll and many](TreeThree/WidthBoostRoll.lean) give the schedule and $s\ge w^{[4]}(8)$. The [last application](TreeThree/Repeated.lean) uses the exact marked/unmarked split, so the final count is $L_+=J^{[s+1]}(L)$.

## Exact lower-bound rule

Use floor division throughout and truncate subtraction at zero. The seed $b$ is [SafeBound.base](TreeThree/SafeBound.lean). Write $g(x)=w^{[x]}(1)$, $H(n,d)$ for [Hyper.op](TreeThree/HyperMath.lean) with seed $n$, depth $d$ and base function $g$, and $\tau(d,e)$ for [Hyper.tax](TreeThree/HyperBudget.lean) at tag 2. Define

$$
a(x)=\max\left(g^{[\lfloor(x-8)/3\rfloor]}(b),
 H(b,b)^{[\lfloor(x-8)/\tau(b,3)\rfloor]}(b)\right).
$$

The [two plays supporting this maximum](TreeThree/UpperShiftReplay.lean) are available in the same restricted game. For $x\ge30$, put $d=a(x)$, $n=d+1$, and define

$$
\begin{aligned}
c&=d+w(d+x-1),\\
r&=\left\lfloor\frac{x+c-(8+n)}{\tau(d,n+3)}\right\rfloor,\\
q&=x+c+H(n,d)^{[r]}(n)-1,\\
J(x)&=q+w(q).
\end{aligned}
$$

In the first free branch we can spend $c$ moves. The starting allowance for the second branch has now grown to at least $x+c$. To use that larger allowance [the proof reserves the shift $n$ at each nested level](TreeThree/WidthBoostPlan.lean). In particular the deeper construction is justified even though its seed changes between pairs. [WidthBoost.loaded](TreeThree/WidthBoostMath.lean) shows the next budget after the two games is at least $J(x)+1$. The subtraction in $q$ converts a next budget back to a move count.

The important inequalities are $d\ge x$, $r\ge 2^{x-4}$ and [the three-application comparison](TreeThree/WidthBoostLevel.lean). Together they give $D(u)<J(x)$ whenever $0<u\le x$ and $x\ge30$. The hierarchy used for comparison involves only towers and iteration. The actual play uses the full $J$.

## The upper calculation

Reuse $a$ from the lower construction. Define $e(x)=x+a(x)-1$ and $k_{\ast}=e^{[b]}(8)+b+2$. The [shift count](TreeThree/UpperShiftGap.lean) satisfies $k_{\ast}\ge4L+20$. In fact, fourteen iterations from 8 already reach $L$.

The ingredients from the [previous ceiling](Ceiling.md) are the minimum $C$ of four estimates, the score function $S$, its bounded inverse $I$, the binary-phase function $Q$ and its bounded inverse $Q^{-1}$. The inverses return the largest input whose output is at most the argument. Define

$$
A(x)=S(Q(x+6)),\qquad B(y)=Q^{-1}(I(y))-6,\qquad
U(k)=S(I(B^{[k]}(C))).
$$

The previous upper bound is $U=U(1)$. The improved one is $U_+=U(k_{\ast})$.

**Why extra moves can lower an upper bound.** The earlier proof maps a real play into a more permissive system of expressions. An upper estimate for that system already exists. If extra expressions can go in front of the encoded play, every real play must fit within the same estimate together with those extras. They are inserted only in the upper-bound argument. They are never counted as legal extra moves of TREE(3).

* [Two coordinates](TreeThree/UpperShiftRoom.lean) hold pairs of expressions. Ten [initial pairs](TreeThree/UpperShiftWarm.lean) leave enough room for both coordinates to start their games with allowance eight. The first coordinate then runs a play of length $b$. Each of its entries permits a fresh play of length $a(x)$ in the second. Advancing the first coordinate costs one vertex, which explains $e(x)$. The [resulting list](TreeThree/UpperShiftReplay.lean) works with all four upper calculations.
* [UpperShift.room](TreeThree/UpperShift.lean) permits every shift $1\le k\le k_{\ast}$. Every extra turn pays for one full application of $A$ by [ShiftBounds.amplified](TreeThree/ShiftBounds.lean). Thus $A^{[k]}(\mathrm{TREE}(3))\le C$.
* [UpperIter.recoverMany](TreeThree/UpperIter.lean) proves that $B$ reverses this inequality on the relevant range. It also proves that applying $A$ again to the recovered budget respects the original cap. Rounding down to a score is safe because [the exact value is a score](TreeThree/Bracket.lean). That second direction lets us compare the two estimates even after rounding.

[UpperIter.gap](TreeThree/UpperIterFinal.lean) gives the longer comparison with $k_{\ast}-1$ applications of $R_1$. [Repeated.interval](TreeThree/Repeated.lean) also compares the estimates using $4L+18$ applications of $A$ itself.

## Scope and reproduction

These statements concern Friedman's uppercase TREE(3), with unordered children, root movement, colour and lowest-common-ancestor preservation, and at most $i$ vertices on turn $i$. They compare successive results in this repository. Independent review of the model and the literature is still needed. The [exact decomposition](Ten.md) still contains unevaluated games.

Run [the verification instructions](README.md#reproduce-the-verification). For the two headline comparisons, inspect [Repeated.lean](TreeThree/Repeated.lean) and search [the transcript](verification.txt) for `Repeated.comparison` and `Repeated.arithmetic`.
