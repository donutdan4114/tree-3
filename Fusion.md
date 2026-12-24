# A full successor step and a smaller upper bound for TREE(3)

**Later result.** [Refinement](Refinement.md) improves both rounded endpoints here and treats the entire family from page 63. The six-block theorem below still applies.

**Start with the entire lower estimate $Z$ from the [20 December 2026 manuscript](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=2). Apply the growth rule $J$ below to it. Keep feeding the result back into the rule until you have done this $Z$ times. Even that number is below our new lower bound.** Lean also verifies a smaller upper bound at the same input as the manuscript's main upper estimate. These are comparisons with specific formulas. The exact value and priority remain open.

[Direct statement](comparison/Direct.lean) · [Both endpoints](comparison/Fusion.lean) · [Reproduce the checks](Comparison.md#reproduction) · [Prior work and reviewers](PRIOR_ART.md)

## How to read the comparison

A superscript in square brackets counts repetitions. If $d$ doubles its input, $d^{[3]}(5)=40$ because the values go $5,10,20,40$. In the clock hierarchy, $F_0$ adds one and $F_{\alpha+1}(u)=F_\alpha^{[u]}(u)$. Thus $F_1$ doubles and $F_2(u)=u2^u$. The index $\omega$ is the first infinite ordinal. At that index we choose the level from the input itself, so $F_\omega(u)=F_u(u)$. Starting with that last rule, take **another** $u$ successor levels. The resulting rule evaluated at $u$ is

$$
J(u)=F_{\omega+u}(u)=F_{\omega+\omega}(u).
$$

All outputs here are finite integers. [CombClock.omega_apply and doubleOmega_apply](comparison/CombClock.lean) verify the two limit conventions. This page uses $F$ for the manuscript library's clock hierarchy (TreeBounds.F, with paperSystem) and $f$ for its structural hierarchy (Standard.F). The finite levels agree. The proof uses each system's own rules at limits.

Let $N=\mathrm{TREE}(3)$, $w$ be the lowercase game, $D=S_3+S_0$, $c=w(w(w(3)))$ and $Z=f_D(c)$. Keep the [manuscript's notation and sequences](https://tree3-bounds.ryansim92.chatgpt.site/review/) fixed. Write $\ell(u)=\lfloor\log_2 u\rfloor$ for $u>0$. For the lower endpoint $L$ defined below, [Direct.manuscript and Direct.extra](comparison/Direct.lean) give

$$
\boxed{F_{\omega+\omega+1}(Z)=J^{[Z]}(Z)
\le J^{[Z+\lfloor\ell(Z)/4\rfloor]}(Z)<L\le N.}
$$

The first expression applies the successor rule once to $J$ at input $Z$. This comparison uses a single choice of fundamental sequences for the clock.

## How the clock fits

1. **Buy room using the original clock.** Two fixed registers hold the state of the manuscript's calculation. Its [eight-arm clock](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=41) already gives more than $F_6(u)$ turns. The extra turns pay for a larger encoding. This avoids paying a quadratic cost at the first turn.
2. **Change the shape.** A new clock has a root with two identical tag branches and one data branch. Each branch is a comb with path lengths encoding a vector. In a comparison at least one earlier tag must land in a later tag. While a tag is fixed, the data enforce the digit order. Changing tags allows a fresh data width. The old clock has too many arms to embed in this new one. The [shape and cost proofs](comparison/CombClock.lean) give more than $J(u)$ moves for the same starting allowance $\mathrm{coreCost}+1000(u+10)$ when $u\ge1000$.
3. **Pay for the next state.** Suppose the original instruction requires resource $p\ge1000$, and the additional clock has reached $b\ge20$. [Diagonal.pay](comparison/Diagonal.lean) proves $F_5(p)+1000J(b)\le J(p+b-20)$. The first term covers the next ordinary instruction. The second covers an increase of one in the count of clock calls.
4. **Count the work done by the stack.** For a counter value $v$ and stack length $m$ use $W(v,m)=v+\ell(v+m)$. Popping a zero raises $v$ by one and preserves $v+m$. Either other instruction keeps $v$ fixed and at most doubles $v+m$. Thus $W$ can increase by at most one. It can fall. The proof needs only the upper limit on its increase.

The input stack has length one. The output stack is empty. With input $x>0$ and output $z=f_D(x)$, [Diagonal.simulation](comparison/Diagonal.lean) gives more than

$$
J^{[q]}(20),\qquad q=W(z,0)-W(x,1)+1.
$$

The last application comes from playing the terminal clock. The initial price is still $1{,}010{,}410+2133x$.

**Why are there enough calls?** For $x\ge6$, $z\ge F_3(x)\ge F_2(F_2(x))\ge 2^{8x}$. Hence $\ell(z)\ge8x$ and $\ell(x+1)\le x$. Above 20 the clock at least quadruples its input. The first $\lfloor\ell(z)/2\rfloor+1$ calls from 20 therefore suffice to reach $z$. There are at least $z+\lfloor\ell(z)/4\rfloor$ calls left. [Direct.atInput](comparison/Direct.lean) proves this for every funded $x\ge6$, including $c$. The argument also explains why tracking the counter alone lost the full successor step.

## Fitting the calculation between the opening and the finish

The exact [local decomposition](TreeThree/PhaseBudget.lean) is $N=B(5+v+d)$, with $v$ the length of the wide stage, $d$ the two-branch maximum at allowance $10+v$ and $B(b)=\mathrm{run}(\mathrm{run}(b)+7)-1$. Here [run](TreeThree/SharedFinish.lean) includes the remaining open game and its one-colour finish. $B$ is strictly increasing. The [carrier translation](comparison/Carrier.lean) places the entire register calculation inside the two-branch stage without raising its cost. Recolouring requires a proof that any new embedding would imply an old one.

For a lower estimate on $v$ take $m,e$ from the [nested construction](Trio.md#a-longer-play). Define

$$
s=w(844424930131964+m+e),\qquad
V=844424930131962+m+e+s,\qquad
K=\left\lfloor\frac{10+V-1010410}{2133}\right\rfloor.
$$

[PhaseBudget.wideFits](TreeThree/PhaseBudget.lean) proves $V\le v$. [Fusion.cost and paid](comparison/Fusion.lean) show that $K$ includes all previously funded inputs, including $c$. Take $C_1$ to be the maximum of $J^{[q]}(20)$ over $1\le x\le K$, with $q$ as above. The maximum avoids any assumption that the structural function $f_D$ increases with input.

A second construction reuses the local rows of [TwinRun](TreeThree/TwinRun.lean). Put $C_2=\mathrm{WidthBoost.jump}^{[\lfloor s/8\rfloor]}(\mathrm{Trio.lower})$. This is another guaranteed start for the finish. In particular [PhaseBudget.localGain](TreeThree/PhaseBudget.lean) beats the same number of iterations of the previous [tower rule](Trio.md#a-longer-play). With $b=\max(C_2,5+V+C_1)$ we have $b<5+v+d$, so $B(b)<N$. Both finishing games remain intact. This step uses restricted game maxima. It does not evaluate them.

## Lowering both ceilings

**The manuscript's ceiling.** Let $t=f_D(3)$, $k=f_{S_3}^{[4]}(3)$, and let $a=M(D,k)$ be the greatest ordinal below $D$ with a raw spelling of length at most $k$ in the manuscript's notation. [Sharper.family](comparison/Sharper.lean) proves

$$
N<f_\beta(x)\quad\text{for every }a\le\beta\le D,\ x\ge k.
$$

Each block of decreases in the lower coordinate already pays for the following reset. Two initial calls and at most two resets suffice to bound the spelling of the remaining index. The manuscript's [§21](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=63) already varied the input using six calls. Here we can also lower the **outer index**. At the same $t$ as in the main theorem, with $H=f_a(t)$, [Sharper.comparison](comparison/Sharper.lean) gives

$$
N<H<f_D(t),\qquad f_a^{[H]}(H)<f_D(t).
$$

We also use $N<f_a(k)$. The relative order of $f_a(k)$ and $f_a(t)$ is left open.

**The project's local ceiling.** Let $\tau$ be the [previous cost](TreeThree/SelfPaidBound.lean). Set $P(g)(y)=g^{[\lfloor y/2\rfloor+1]}(y)$, $g_0=\tau$ and $g_{i+1}=P(P(g_i))$. Write $h(x)=g_{x-1}^{[x]}(x)$ for $x\ge1$ and $r(x)=h^{[\lfloor x/40\rfloor]}(x)$. At allowance $x\ge1000$, the open game lasts at least $\tau(r(x))+11$ moves. [DoubleTax](TreeThree/DoubleTax.lean) uses that fact inside an auxiliary game with an established upper limit. If the original game ran too long, the auxiliary game would exceed its limit.

The resulting inverse calculation gives a new ceiling $A$ from the previous $A_0=\mathrm{SelfPaid.high}$. We get $N\le A<A_0$ and even $\tau^{[A]}(A)\le r(A)\le A_0$. [DoubleTax.arithmetic](TreeThree/DoubleTax.lean) separately improves the bound using only arithmetic recursions.

## The combined interval

By the [exact endgame](TreeThree/Bracket.lean) $N=\mathrm{score}(u)$ for a particular unknown turn $u$. Write $\mathrm{last}(y)$ for the largest index with score at most $y$. Take

$$
i=\mathrm{last}(B(b))+1,\qquad
j=\mathrm{last}(\min(A,H-1,f_a(k)-1)).
$$

The old lower endpoint was $p=\max(\mathrm{Trio.lower},\mathrm{Compare.improved}+1)$ from [Linked.interval](comparison/Linked.lean). The old upper endpoint was the smaller of $A_0$ and $f_D(t)-1$. [Fusion.interval and Fusion.indices](comparison/Fusion.lean) prove

$$
\boxed{p<L=\mathrm{score}(i)\le N\le\mathrm{score}(j)<\min(A_0,f_D(t)-1)},\qquad i\le u\le j.
$$

We do not have $i=j$. The proof pinpoints the unknown turn more tightly without computing it. One target for an exact argument is the first unsolved maximum in the six blocks below.

## Six compulsory blocks

In every longest three-colour game, turn 844,424,930,131,971 has nine vertices. The next turn begins a game of unordered triples with a fixed five-vertex frame. All six blocks start at their full allowance, and so does the move immediately after them. [TrioMore.sizes](TreeThree/TrioMoreFinal.lean) gives these **final** sizes.

| Block | Branch sizes during the block, in any order | Last whole tree |
| ---: | --- | ---: |
| 1 | All at least 3 | 14 |
| 2 | One 2, the other two at least 3 | 13 |
| 3 | At least two 2s, no singleton | 11 |
| 4 | One 1, the other two at least 3 | 12 |
| 5 | One 1, one 2, the other at least 2 | 10 |
| 6 | At least two 1s | 8 |

The sizes can increase between blocks. For example, the fourth block begins after the first singleton becomes available. It has a different minimum. The six numbers alone do not tell us the turn numbers of those endings.

Let $t$ be the total starting allowance shared by the three branches, increasing by one per move. The target is $t=844424930131967$. Let $Q(t)$ and $P(t)$ be the respective maximum lengths for blocks 1 and 4, with the singleton in block 4 still costing one. Write $T$ for the game with no singletons and $M$ for the game with exactly one. The [exchange proof](TreeThree/TrioMoreCut.lean) allows several incomparable minimal shapes. There are two rooted trees on three vertices, a path and a fork. [Changing a fixed edge to a singleton](TreeThree/TrioMoreShift.lean) saves a vertex. For $t\ge26$ the [exact recurrences](TreeThree/TrioMoreLength.lean) are

$$
T(t)=Q(t)+M(t+Q(t)-1),\qquad M(t)+1=P(t)+w(t+P(t)-4).
$$

For $t\ge27$ put $a=T(t)$ and $b=M(t+a)$. The [full triple length](TreeThree/TrioMoreNatural.lean) is $a+b+w(t+a+b-3)$. At the actual first input [a new division](MarkedBlock.md) gives $Q(t)$ as two plus two successive maxima. The three functions $P,Q,w$ still require evaluation at the relevant arguments. A further split must account for the different embedding behaviour of the two three-vertex trees.
