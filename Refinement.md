# Tighter bounds for TREE(3) and two reductions of the remaining games

**Historical comparison.** [The next proof](Fresh.md) improves both endpoints below. The names and formulas here describe the previous interval.

**The exact value is open.** Write $N=\mathrm{TREE}(3)$. Starting from the entire lower bound $Z$ of [*Two bounds for TREE(3)*, 20 December 2026, Theorem 1](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=2), apply $F_{\omega^2}$ to the current number $Z$ times. This still gives less than our new lower bound $L$. On the upper side, the new bound $U$ improves **every input** in [the family on page 63](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=63).

[Both endpoints in Lean](comparison/Refined.lean) · [Verification transcript](comparison/verification.txt) · [Build instructions](Comparison.md#reproduction) · [Prior work and review questions](PRIOR_ART.md)

## Main comparison

Use $w$ for the unlabelled weak tree function, $D=S_3+S_0$, $Z=f_D(w(w(w(3))))$ and $T_i=f_{S_3}^{[i]}(3)$. A bracketed superscript counts repetitions. The letter $f$ denotes the manuscript's structural hierarchy (Standard.F). The letter $F$ denotes the clock hierarchy (TreeBounds.F with paperSystem). They agree at finite levels. The [previous guide](Fusion.md#how-to-read-the-comparison) explains the conventions.

Let $S$ without a subscript be [the endgame score](TreeThree/Bracket.lean). It takes a proposed turn number and gives the final length forced by the endgame calculation. We know $N=S(u)$ for a particular unknown turn $u$. We also know $S(y)\ge y$. The following statements use the same two endpoints throughout.

$$
F_{\omega^2+1}(Z)< L\le N\le U,\qquad
S^{[U]}(U)< f_D(x)\quad\text{for every }x\ge T_6 .
$$

[Refined.full and Refined.paper](comparison/Refined.lean) include both $x=f_D(3)$ and $x=f_{S_3+2}(3)$. In addition, if $L_0,U_0$ are the [previous rounded endpoints](Fusion.md#the-combined-interval) from [commit c40dc18](https://github.com/donutdan4114/tree-3/commit/c40dc18), then [Refined.interval and Refined.separation](comparison/Refined.lean) give

$$
L_0\le S^{[b]}(L_0)<L\le N\le U<S^{[U]}(U)\le U_0 .
$$

Here $b$ is the explicit number of extra iterations funded below. The inequalities measure the improvement in whole applications of the endgame formula. They give no estimate of the fraction of the remaining gap we have closed.

## A nested clock

At finite levels start with $F_0(n)=n+1$ and put $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$. Think of a block of levels as one more round of letting the input choose the level. In the clock system,

$$
F_{\omega}(n)=F_n(n),\quad
F_{\omega(j+1)}(n)=F_{\omega j+n}(n),\quad
J(n)=F_{\omega^2}(n)=F_{\omega n}(n)
$$

for positive $n$ and finite $j$. The old clock used two blocks. This one uses $n$ blocks. [NestedClock.strict_gain](comparison/NestedClock.lean) proves a strict gain at every $n\ge3$.

1. **Keep the tree comparisons under control.** Each layer has a ternary root, two identical combs holding a tag and a continuing branch. The continuing branch contains ternary branching and cannot enter a binary comb. With the same number of layers on both sides, an embedding must respect every layer in order. This is [pileReflect](comparison/NestedClock.lean). A decreasing tag rules out a comparison even if we change the number of digits available deeper inside the tree.
2. **Pay for all the layers.** For $n\ge1000$ the manuscript's eight-arm clock first earns a reserve of $100n^3$. The later trees have smaller branching degree inside the clock. The two register values stay fixed throughout this step. Starting with the same allowance $\mathrm{coreCost}+1000(n+10)$ gives more than $J(n)$ moves by [NestedClock.square](comparison/NestedClock.lean).
3. **Change registers.** [Square.pay](comparison/Square.lean) proves $F_5(p)+1000J(y)\le J(p+y-20)$ for $p\ge1000$ and $y\ge20$. This pays for both the next instruction and a new clock. [Diagonal.Engine.simulation](comparison/Diagonal.lean) carries the extra resource through the stack computation. The initial cost is $1010410+2133x$ for input $x$.
4. **Start from the full published expression.** The argument using [counter and stack length](Fusion.md#how-the-clock-fits) works with the larger clock. For $x\ge6$ and $z=f_D(x)$, the guarantee at input $x$ covers at least $J^{[z+\lfloor(\log_2 z)/4\rfloor]}(z)$. [Square.output](comparison/Square.lean) proves this with the stated limit rules. The old manuscript input is still affordable.

## Paying for the lower endpoint

Keep the [previous notation](Fusion.md#fitting-the-calculation-between-the-opening-and-the-finish) for the guaranteed width $V$, the finishing function $B$ and the two-branch guarantee $C_2$. The true input to $B$ is $5+v+d$ with actual width $v$ and two-branch duration $d$. Write $q=\lfloor\mathrm{NestedRun.length}/3\rfloor$ and

$$
b=w^{[\lfloor q/4\rfloor-5]}(V).
$$

[ExtraWidth.rows and reserve](TreeThree/ExtraWidth.lean) start the middle game at half the former seed, rounded down. This buys $q+\lfloor q/4\rfloor$ rows. The first row restores at least the old seed and the rest imply $64b\le v$. We can therefore fund all inputs through

$$
K'=\left\lfloor(10+60b-1010410)/2133\right\rfloor .
$$

Let $C$ be the greatest [Square.gain](comparison/Square.lean) over inputs $1$ through $K'$. Let $e$ be the old pre-finish input (Fusion.lower) and let $A$ be the result of applying WidthBoost.jump another $4b$ times to $C_2$. Then [Refined.early](comparison/Refined.lean) gives

$$
e'=\max(A,e+4b,5+60b+C)<5+v+d .
$$

Take $L=S(\mathrm{last}(B(e'))+1)$ where $\mathrm{last}(z)$ is the greatest index with score at most $z$. This is the next score strictly above $B(e')$. It is at most $N$. Prepending a ternary tree in the free game gives $S(B(y)+1)\le B(y+3)$. [ScoreRun.rounded](TreeThree/ScoreRun.lean) accounts for the rounding of the old lower bound and gives $S^{[b]}(L_0)\le B(e+4b)\le B(e')<L$.

## A uniform upper bound

The distinction that matters is between the length of an ordinal expression and the larger number that pays for using it. Put $m_i=\max(8192,i+32)$, $G(i)=F_6(m_i)$ and $C(i)=F_7(m_i)$. The earlier proof spent up to $T_4$ and allowed an expression that long. The bound $G(i)$ on the expression itself is much smaller.

Take $r$ to be the last $i$ with $C(i)\le T_4$, found by bisection. Let $M(D,s)$ be the greatest ordinal below $D$ with a spelling of length at most $s$ under the manuscript's conventions. Set

$$
a=M(D,T_4),\qquad c=M(D,G(r)),\qquad X=C(r).
$$

[Compact.edge, steps and family](comparison/Compact.lean) prove $X\le T_4$, $c+2\le a<D$, and

$$
N<f_\beta(x)\qquad (x\ge X,\ c\le\beta\le D).
$$

**Why does this work?** In the [earlier accounting](comparison/Sharper.lean), each of at most two resets was already paid for. Hence any relevant initial segment ending at $i$ has $C(i)\le T_4$, so $i\le r$. Its remaining expression fits in $G(r)$ symbols. Two successor symbols still fit within the earlier length budget. The proof verifies that the hierarchy can reach those two successors from any $\beta$ between $c+2$ and $D$ at input $x\ge X$. This access argument matters because ordering the indices alone would be insufficient.

The [endgame calculation](comparison/ScoreCost.lean) gives $S(y)\le F_y(y)$ for $y\ge10$. [Compact.gap](comparison/Compact.lean) uses that inequality and the two successors to get

$$
S^{[h]}(h)<f_\beta(x),\quad h=f_c(x),\quad x\ge X,\quad c+2\le\beta\le D .
$$

**A single endpoint for every input.** Define

$$
H=\min_{X\le x\le f_c(X)} f_c(x)-1 .
$$

This is a bounded minimum over explicit numbers. Any larger $x$ gives $f_c(x)>x>f_c(X)$, so [Compact.universal](comparison/Compact.lean) gives $H<f_c(x)$ for **all** $x\ge X$. This avoids assuming monotonicity in the input at a transfinite index. The simple expression $f_c(X)-1$ alone is also an upper bound for $N$.

**The second ceiling.** On the local side let $R$ be [DoubleTax.rate](TreeThree/DoubleTax.lean), $V(y)=R^{[R(y)]}(y)$ and $A_0$ the former local ceiling. [TaxNext](TreeThree/TaxNext.lean) starts from $y\mapsto\max(3y+1,R(y))$. It uses the existing growth recursion at a fixed depth, with a one-unit input shift to absorb the cost of the larger starting rule. At input $y$ it can repeat the resulting operation $\lfloor\sqrt y\rfloor$ times. Inverting the cost and rounding down to a score gives $A$ with

$$
N\le A<A_0,\qquad V^{[\lfloor\sqrt A\rfloor]}(A)\le A_0.
$$

[TaxNext.growth](TreeThree/TaxNext.lean) also proves this comparison between the two arithmetic ceilings. That version sets its depth by starting at 256 and applying the tower-of-twos function 256 times. It avoids unknown game maxima.

**Round once more.** Put $U=S(\mathrm{last}(\min(A,H)))$. Since $N$ is itself a score, $N\le U$. The map $y\mapsto S^{[y]}(y)$ is monotone. Applying the gap estimate at $h=f_c(x)$ gives

$$
S^{[U]}(U)< f_\beta(x)\qquad(x\ge X,\ c+2\le\beta\le D).
$$

At $\beta=D$ this covers [page 63](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=63). At $\beta=a$ it covers both earlier ordinal estimates. [Refined.paid](comparison/Refined.lean) proves that the same iterated score fits under $A_0$. A positive number of iterations produces a score, so it also fits below the old rounded endpoint $U_0$. This proves the claimed separation without having to decide which upper method won.

## What remains after the one-colour block

**Further result.** [The one-count theorem](Counting.md) now determines the entire remaining length under $M+2b+2<2t+3p$, with $b=7$ or $9$. A test on a single intermediate size also suffices. The older results below continue to apply in the wider range where the arms need only satisfy a size threshold.

The [six compulsory blocks](Fusion.md#six-compulsory-blocks) involve two residual games on unordered triples. In one game a singleton accompanies two arms of size at least three. In the other all three arms have size at least three. The cost is the sum of the sizes, including the singleton if present. The allowance starts at $t$ and rises by one each move. An earlier triple cannot embed arm by arm after a permutation.

Let $M$ now denote the optimal length **of the residual game**, $p$ the length of any prefix of an optimum and $s=t+p$. A surviving triple has no earlier triple embedding into it. Count shapes up to mutual embedding. Write $d=7$ for the singleton game and $d=9$ for the three-large-arm game.

| When this holds | What the proof gives |
| --- | --- |
| $M+k(9k+5)<kt+(k+1)p$ | Separate every surviving shape having at least two arms of size at least $k+2$. |
| $M+46<2t+3p$ | With $k=2$ the remaining optimization has at most one arm larger than three per move. |
| $M+d\le t+2p$ | The exact remaining length equals the number of surviving shapes. |

**Why counting works.** Surviving shapes are closed under pruning within the game. A large surviving shape forces many smaller ones to occur, since an omitted affordable shape could be inserted. Pruning two arms independently gives [a rectangle of distinct shapes](TreeThree/TrioNextGrid.lean), distinguished by the two largest arm sizes. If a survivor has cost at least $s$ and two arms of size at least $k+2$, [rectangleBound](TreeThree/TrioNextBounds.lean) forces $ks\le M-p+k(9k+5)$. The first row contradicts this. All those shapes therefore already fit. [Paid.reduction](TreeThree/TrioNextSplit.lean) proves their exact contribution is their count. They can be moved to the front of an optimal continuation, advancing the allowance by that count. This is an existence result about reordering.

For $k=2$ and a remaining move with one arm of size at least four, the smaller arms form an unordered tag. [TrioNext.tagged](TreeThree/TrioNextTag.lean) reduces embedding between two such moves to equal tags and embedding of the long arm. The path and fork on three vertices are incomparable. The proof leaves moves with all arms small to be handled separately.

**Can we use this without knowing $M$?** Yes, in two ways.

* For $k\ge1$ and $s\ge2k+7$ it suffices to test whether any surviving shape with the two specified large arms has cost **exactly** $s$. A larger survivor could be pruned to that cost. [TrioNext.paidIff](TreeThree/TrioNextLayer.lean) proves this test without assuming optimality. The reduction of the remaining length uses an optimal continuation.
* If $m$ is any certified upper bound on $M-p$ and $s\ge6\lfloor\sqrt m\rfloor+23$, take $k=1+\lfloor 2m/(s-5)\rfloor$. [TrioNext.adaptive](TreeThree/TrioNextAdaptive.lean) proves the separation. Indeed $18k+5\le s$ and $2m<k(s-5)$.

For the first unresolved triple game $t=844424930131967$, [TrioNext.actual](TreeThree/TrioNextFinal.lean) gives the last two tests as $M<3p+1688849860263888$ and $M\le2p+844424930131958$. They describe what happens near one third and one half of that game. We still lack a way to evaluate the earlier surviving sets and their optimum at this allowance.

## Comparison limits

The lower and upper comparisons use the pinned TreeBounds release. [Phyrion1343's independent interval](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Linear.lean) uses different successor and limit rules. [At smaller indices](Normalize.md) the two conventions change order twice. Its relation to this pair of endpoints remains unresolved. The [address translation](address/Bridge.lean) verifies its weak premise separately. See [the source review](PRIOR_ART.md#other-formalizations) for the precise scope.
