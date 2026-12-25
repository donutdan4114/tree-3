# A smaller upper bound for TREE(3)

[The later comparison](NestBound.md) raises the lower endpoint from VectorClock and retains the upper endpoint from ShiftClock. The formulas below record the earlier result.

**Verified 24 December 2026 UTC.** Let $N$ be uppercase TREE(3). Trees have three colours and unordered children. Embeddings are injective, preserve colours and meets, and may move the root. Turn $i$ allows at most $i$ vertices.

Write $S$ for [Bracket.score](TreeThree/Bracket.lean), the formula converting a turn in the endgame into a length. Write $P(x)=S^{[x]}(x)$, with brackets denoting iteration. Start at the new upper bound $H$ and apply the formula as many times as the bound itself. The result still fits within the previous upper bound $U$.

$$
\underbrace{\mathrm{VectorClock.low}}_{L} \le N \le H < P(H) \le
\underbrace{\mathrm{Fresh.high}}_{U}.
$$

[ShiftClock.interval, gap and separation](comparison/ShiftClock.lean) prove these inequalities with the [existing lower bound](GraftVectors.md). We have no estimate of the distance from either endpoint to $N$.

## Why two improvements are needed

The old bound takes the smaller of two estimates, then rounds down to the largest value of $S$ that fits. Write this operation as $Q(b)=S(\mathrm{last}(b))$. It preserves an upper bound on $N$ because $N$ is itself a value of $S$. See [Bracket.formula and inverse](TreeThree/Bracket.lean).

| Calculation | Previous estimate | New estimate | Lean comparison |
|---|---|---|---|
| Local two-colour games | $A_0=$ TaxLeap.Diagonal.high | $A=$ ShiftTax.high | [$N\le A$ and $P(A)\le A_0$](TreeThree/ShiftTax.lean) |
| Ordinal descent | $C_0=$ TrimSeed.ceiling | $C=$ RapidSeed.ceiling | [$N\le C$ and $P(C)\le C_0$](comparison/RapidSeed.lean) |

Take $H=Q(\min(A,C))$. By monotonicity $P(H)\le\min(A_0,C_0)$. As $H\ge N\ge1000$, the last step computing $P(H)$ is an application of $S$. Hence $P(H)\le Q(\min(A_0,C_0))=U$. The proof works whichever estimate is smaller. Improving just one entry could leave the answer unchanged.

## A longer preliminary play inside the local estimate

[The earlier calculation](Fresh.md#two-smaller-estimates-from-the-local-games) uses two nested constructions to charge a proposed length for the amount of play it would require. We run that calculation inside a smaller class, leaving a separate class available to play first.

A tag of length $j$ is a blue root above a green path with $j$ vertices. In the auxiliary two-colour game, Low consists of Safe trees avoiding tag 2. Plain consists of Safe trees avoiding tag 1. Every Plain tree belongs to Low.

1. Start with a single blue leaf. Reserve the three-vertex pattern of two blue leaves below a green root. [ShiftTaxPair](TreeThree/ShiftTaxPair.lean) shows that wrapping the tree with a pure-green side preserves avoidance. A comparison at the root would need blue on both sides. A comparison below the root would need the old pattern in one side.
2. Use that pattern for the inner replay and tag 1 for the outer replay. [ShiftTaxGuard](TreeThree/ShiftTaxGuard.lean) and [ShiftTaxPlay](TreeThree/ShiftTaxPlay.lean) give the full construction in Low. The inner cost at parameter $x$ rises to $6x^2+59x+506$. At zero the starting allocation still suffices since $506+2+2\le512$. The outer marker shrinks from thirteen to ten vertices. [ShiftTax.capacity](TreeThree/ShiftTax.lean) checks the five calls at depth determined by $\lfloor\sqrt{x}/16\rfloor$ under the original lower limit on the depth.
3. Before this play, use only Safe trees containing tag 2. [ShiftTaxFront](TreeThree/ShiftTaxFront.lean) begins with that tag alone at allowance eight. Each further application of the gain construction costs three units. Twenty applications followed by $\lfloor x/4\rfloor$ more earn at least $x$ moves. The last earns at least $P(x)$. The starting allowance required is $8+60+3\lfloor x/4\rfloor+3\le x$ for $x\ge1000$.
4. No earlier tree containing tag 2 can enter a later Low tree. Thus the maximum in Low at $P(x)$ fits in the maximum in Safe at $x$. Apply the resource calculation at $P(N)$ and the original recovery theorem at $N$. This gives $P(N)\le A_0$. Invert the nondecreasing cost by bisection and round down to obtain $A=Q(\max\{z:P(z)\le A_0\})$.

[ShiftTax.arithmetic](TreeThree/ShiftTax.lean) gives the analogous strict improvement of the purely arithmetic version of the local bound, independently of the external library.

## A faster charge for ordinal descent

Use the structural hierarchy $f$ from the [pinned December release](Comparison.md#reproduction). A successor applies the preceding function exactly $x$ times to $x$. Put

$$
\Delta(x)=f_x(x),\quad K(x)=\Delta^{[x]}(x),\quad R(x)=K^{[x]}(x),\quad
J(i)=\Delta^{[i+1]}(8192).
$$

Write $B(i)=f_7(\max(8192,i+32))$, $G(i)=f_6(\max(8192,i+32))$ and $p=B\circ J$. Keep the threshold $T=f_{S_3}^{[3]}(3)$. [TrimSeed](comparison/TrimSeed.lean) charged $p(K^{[i+1]}(8192))$ for reaching turn $i$. [RapidSeed](comparison/RapidSeed.lean) charges $p(R^{[i+1]}(8192))$. Let $v$ be the greatest $i$ whose new charge fits $T$. Put $X=B(v)$, $D=S_3+S_0$ and $c=M(D,G(v))$, using the manuscript's bounded ordinal approximation $M$. The new estimate is

$$
C=\min_{X\le x\le f_c(X)} f_c(x)-1.
$$

The minimum avoids assuming that $f_c$ is increasing in its input.

* **Paying the first turn.** For $8192\le x$ and $u<x$, the previous double estimate gives $p(u)\le K(K(x))\le R(x)$. Since $R(3)>8192$, put $u=R(8192)$ and $x=R(R(3))$. This pays the initial charge within $R^{[3]}(3)=f_{\omega+3}(3)$. The old access proof covers it in one call at $S_3$.
* **Paying the next turn.** If $p(R^{[i+1]}(8192))\le x$, then $8192\le x$ and $R^{[i+1]}(8192)<x$. Apply the same estimate at $R(x)$. The next charge fits $R(R(x))\le f_{\omega+3}(x)$. The existing descent proof now works with this larger charge throughout the first two resets.
* **Measuring the gap.** In particular $v\ge1$. For $i\ge1$ we have $R^{[i]}(8192)>K^{[i+1]}(8192)\ge B(i)+4$. The strict step first uses $8192>2$ and then strict increase of $K$. This supplies at least $B(i)+5$ calls to $K$ on the final application of $R$. Thus the old turn is at least $B(v)+4$. The old cutoff admits two successors above the new cutoff. Applying the resulting gap at an input attaining the old minimum gives $P(C)\le C_0$.

## Verification and limits

Run the [main checks](verification.txt) and the [separate pinned comparison](comparison/verification.txt). The latter verifies both the ordinal improvement and its combination with the local estimate. [Independent searches and reviewer questions](PRIOR_ART.md#another-step-below-the-rounded-upper-bound) cover the three comparisons. This leaves open which branch of the minimum wins, how the estimate compares to other growth conventions and the value of the remaining game maxima.
