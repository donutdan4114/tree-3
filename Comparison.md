# Improving the December 20 lower bound for TREE(3)

**Latest comparison.** [NestClock](comparison/NestClock.lean) raises the [rounded lower bound](NestBound.md) above the [previous one](GraftVectors.md) and retains the [upper bound](Shift.md) from [ShiftClock](comparison/ShiftClock.lean). Both use the same pinned sources and conventions.

**Previous comparison.** [Fresh](Fresh.md) improves both rounded endpoints and [Iteration](comparison/Iteration.lean) compares the new upper bound with the full December family. See the shared build instructions below.

**Earlier comparison.** The [new bound](Fusion.md) replaces the level-six calculation by a complete successor step, retains the two finishing games and lowers both ceilings. This page records the earlier proof and the shared build instructions.

Let $Z$ be the lower estimate in [*Two bounds for TREE(3)*, revision of 20 December 2026](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=2). **Start at the full number $Z$. Apply that paper's level-six function to it, then to the result, and continue for $\lfloor Z/2\rfloor+1$ applications. The result is still strictly below TREE(3).** We also retain a long opening in addition to that number.

[Linked.direct](comparison/Linked.lean) checks this against the same ordinal notation and fundamental sequences. The comparison concerns one displayed bound. No claim of a best known bound follows. The paper already contains ingredients for improvements, including a single level-six step. [Prior work](PRIOR_ART.md) separates those ingredients from the repeated calculation.

## Precise statement

Write $w$ for the weak tree function with allowance $i+x$ on turn $i$ at parameter $x$. Here $F=f_{S_3+S_0}$ and $G=f_6$ use **Standard.F** from the paper's [Lean release](https://tree3-bounds.ryansim92.chatgpt.site/review/). The superscript $[k]$ means $k$ applications. At finite levels start with $f_0(n)=n+1$ and set $f_{i+1}(n)=f_i^{[n]}(n)$. Take

$$
c=w(w(w(3))),\quad Z=F(c),\quad R(z)=G^{[\lfloor z/2\rfloor+1]}(z).
$$

The [manuscript](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.tex) and **TreeBounds.Standard.lower_bound_TREE_three** give $Z<\mathrm{TREE}(3)$. With our opening length $P$ and guarantee $M$ below, Lean gives

$$
Z<G(Z)<R(Z),\qquad P+R(Z)\le M<\mathrm{TREE}(3).
$$

In particular $M+1$ is a lower bound. The comparison works at the paper's original input $c$ itself.

## How the opening pays for the calculation

The paper's [section 12](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=31) uses an eleven-move opening and then an optimal one-colour game in a single branch. It next uses two equal paths beside a free branch, first with three vertices on each path, then two. Its source also allows a pair of singletons. [Fourth.lean](comparison/Fourth.lean) verifies the simple alternative of putting a fourth optimal weak game there.

We use a longer descending list of pairs, extending [an earlier construction here](Repeated.md#how-the-longer-play-fits). After the first $A=w(3)$ moves in the free branch, put

$$
d=\lfloor(A+3)/2\rfloor=422\,212\,465\,065\,981.
$$

Use paths on $j$ vertices for $j=d,d-1,\ldots,1$. At each $j$ play a whole weak game in the free branch. Its first parameter is 3. Each successive parameter is the number of moves in the preceding row.

A row with parameter $b$ needs initial allowance $5+2j+(b+1)$. The first row fits at $12+A$. Completing it gives $w(b)$ further vertices of allowance and the paths shorten. To embed an earlier row into a later one, at least one earlier path would have to fit in a shorter path. For a fixed pair, an embedding implies a comparison in the free game. [Ladder.rows and Ladder.opening](comparison/Ladder.lean) check the fit and separation conditions including the boundary with the subsequent calculation.

$$
P=11+A+\sum_{j=1}^{d} w^{[j]}(3),\qquad
K=\left\lfloor\frac{1+P-1\,010\,410}{2133}\right\rfloor.
$$

The first game of length $A$ and the first paired row both contribute $w(3)$. The external simulation costs $1\,010\,410+2133x$ at input $x$. The first four paired rows already imply $K>c$ by the source's quadratic weak bound. The proof handles every $1\le x\le K$.

## Reusing the spare turns

In [sections 15 and 16](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=41) an ordinal computation proceeds in blocks of legal trees. Each block acts as a clock. Its length pays for representing the following instruction at the next available turn. The ordinary parameter $p$ is at least 1,000. The last block already lasts more than $G(p)$ turns with $p\ge F(x)$. [Surplus.lean](comparison/Surplus.lean) checks the consequence $P+G(F(x))<\mathrm{TREE}(3)$.

[**Cascade.lean**](comparison/Cascade.lean) uses spare moves at **each** instruction. If the machine currently holds the natural number $v$, let $b=G^{[\max(v-x,0)]}(20)$. Reserve $1000\max(b-20,0)$ additional vertices of allowance and use clock parameter $p+\max(b-20,0)$. Initially $v=x$, so the extra cost vanishes.

The key inequality in **replenish** is

$$
f_5(p)+1000G(b)\le G(p+\max(b-20,0)).
$$

Indeed $G(q)$ iterates $f_5$ exactly $q$ times from $q$. With $q=p+\max(b-20,0)$ the first $b+1$ iterations already cover both $f_5(p)$ and $G(b)$. There are at least ten steps left and each at least doubles a positive argument. The resulting factor 1,024 suffices. The ordinary next cost is below $f_5(p)$, and the machine value can rise by at most one per step. Hence the extra allowance covers the next reserve. A decreasing instruction rank prevents an earlier block from embedding in a later one.

At the last state $v=F(x)$. The final block yields this bound for every funded positive $x$.

$$
P+G^{[F(x)-x+1]}(20)<\mathrm{TREE}(3).
$$

For $x\ge6$, the proof gives $z=F(x)\ge4x$. At most $\lfloor z/4\rfloor$ applications to 20 already reach $z$, leaving at least $\lfloor z/2\rfloor+1$ more. This proves the advertised comparison at $c$. The full guarantee [Compare.improved](comparison/Compare.lean) is

$$
M=P+\max_{1\le x\le K}G^{[F(x)-x+1]}(20).
$$

Taking the finite maximum avoids assuming monotonicity of the transfinite level in the input.

## Are the games the same?

[Transfer.lean](comparison/Transfer.lean) translates lists of coloured addresses into finite rooted orders. [Reverse.lean](comparison/Reverse.lean) assigns addresses to the vertices of finite meet tables. Both translations preserve size and prevent a new forward embedding. [Linked.lean](comparison/Linked.lean) proves equality of the two uppercase functions for **every colour count** and of the two weak functions for **every initial offset**. The equality at lowercase three transfers a single proof, so it supplies no independent second proof.

With $L',H$ from [the separate construction](Trio.md), the combined interval is

$$
\max(L',M+1)\le \mathrm{TREE}(3)\le\min(H,F(F(3))-1).
$$

We have not determined which argument wins either comparison. Both the previous local interval and the December paper's displayed lower estimate are strictly improved. The upper estimate $F(F(3))-1$ comes directly from the paper's strict upper bound.

## Comparing different growth rules

[Normalize](Normalize.md) compares the structural hierarchy with a local model of a second hierarchy at lower indices. The Lean proof covers the two changes of order around $\omega^2$. The extension to all finite exponents remains a draft.

## Reproduction

After the [main build](README.md#reproduce-the-verification), run `./comparison/verify.sh`. This is an optional, separate check with its own [transcript](comparison/verification.txt). The [script](comparison/verify.sh) accepts an existing ZIP path as an argument. Otherwise it downloads the [external archive](https://tree3-bounds.ryansim92.chatgpt.site/downloads/TREE3-Lean-Verification.zip), checks the pinned SHA-256 before extraction, compares package revisions and shares the existing dependencies. It builds the original library and checks the 30 extra files against it. The external library is not redistributed here.

The archive identifies revision `58eb6dd0aa3abb2a77e619960c7528d063f0d065`. A later revision may change its download URL or checksum. The verified archive's SHA-256 is `aef2b30e91d6dee0c271a6255770892e3c36225a5a72841b2ae7f3345ec137a3`.
