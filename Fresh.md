# How both bounds for TREE(3) improved

**The exact value remains open.** Start with the *entire* lower bound $Z$ from [*Two bounds for TREE(3)*, 20 December 2026, Theorem 1](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=2). Apply $F_{\omega^3}$ to that number. Feed the result back in until you have applied the function $Z$ times. Even that falls short of the new lower bound.

**The upper bound fell twice.** Take the new upper bound and apply the endgame formula as many times as the number itself. Repeat that whole procedure with the output. The result still fits under our previous upper bound. We know of no way to estimate how close either bound is to the answer.

[Combined Lean theorem](comparison/Fresh.lean) · [Uniform comparison](comparison/Iteration.lean) · [Verification transcript](comparison/verification.txt) · [Reproduction](Comparison.md#reproduction) · [Prior work and possible reviewers](PRIOR_ART.md#smaller-ordinal-estimates-a-four-way-clock-and-variable-depth-local-bounds)

## The same two numbers throughout

Use Friedman's game with three colours, nonempty rooted trees, unordered siblings, movable roots, preservation of colours and binary meets and a vertex allowance of $i$ on turn $i$. An earlier tree must never embed in a later one. In the one-colour game $w(x)$, turn $i$ allows $x+i$ vertices. In particular [the solved weak game](WeakOpening.md) has $w(3)=844424930131960$.

Let $N=\mathrm{TREE}(3)$ and let $L_0,U_0$ be the [previous endpoints](Refinement.md) in [commit 4a069b9](https://github.com/donutdan4114/tree-3/commit/4a069b9). A bracketed exponent counts repetitions. Write $S$ without a subscript for [the endgame score](TreeThree/Bracket.lean). For some still unknown turn $u$, $N=S(u)$. Write $P(y)=S^{[y]}(y)$.

With $L$ and $U$ from [Fresh](comparison/Fresh.lean), **interval** and **separation** give

$$
L_0\le S^{[b]}(L_0)<L\le N\le U<P(U)\le P(P(U))\le U_0 .
$$

The number $b$ comes from the first three-branch games. The comparison uses the actual rounded bounds. The manuscript uses two different hierarchies. Its structural hierarchy is $f$, its clock hierarchy is $F$. They agree at finite levels. Use $D=S_3+S_0$, $Z=f_D(w(w(w(3))))$, $T_i=f_{S_3}^{[i]}(3)$ and $J=F_{\omega^3}$. By **full**, [Direct.logBound](comparison/Direct.lean) and strict growth,

$$
F_{\omega^3+1}(Z)=J^{[Z]}(Z)
< J^{[Z+\lfloor(\log_2 Z)/4\rfloor]}(Z)< L.
$$

## Fitting a longer play into the first unresolved block

Immediately after the optimal one-colour game, every longest play reaches an [unordered triple game](Counting.md#which-game). In **Three** all three arms have at least three vertices. In **Pair** one arm is a singleton and the other two have at least three. Write $M_3(t),M_2(t)$ for the maximum lengths with total arm budget $t$ increasing by one per turn. Any permutation of the arms can witness an embedding.

**A guard that costs no extra row.** Take an optimal sequence for $w(x)$, with first tree $A$. For each tree $T$ in that sequence, including $A$, start a row of moves. In a Pair move use a singleton, $T$ under two new unary roots, and a fork whose children are $A$ and the current tree of a fresh one-colour game.

A fork entering the padded tag has to pass through both unary roots. The fork is too large to fit inside $A$. In any later tag, such a match would embed $A$ into a later tree of its own game. Thus forks have to match forks. [GuardPair](TreeThree/GuardPair.lean) handles cancellation of $A$ even when the fork root moves. The first row costs at most $2x+y+7$. Charging one more vertex for the next tag leaves enough to start the next row at $w(y)$. This gives

$$
M_2(t)\ge w^{[w(x)]}(y)\qquad(y\ge1,\quad t\ge2x+y+7).
$$

For **Three** replace the singleton of a Pair play by the padded tag. Put a fork with the same guard $A$ around each of the other two arms. The extra cost is exactly $|T|+2|A|+3$. Set $G(y)=w^{[w(y)-1]}(y)$. A full Pair play starting at $3y+7$ supplies at least $w(G(y))\ge4G(y)+6$ moves. This pays for the next tag and the new seed. [GuardTriple.play](TreeThree/GuardTriple.lean) and [allRows](TreeThree/GuardTriplePlay.lean) give

$$
M_3(t)\ge4G^{[w(x)]}(y)+6\qquad(y\ge10,\quad t\ge3x+3y+13).
$$

At the actual first budget $t=844424930131967$, choose $x=281474976710640$ and $y=11$. The cost is **844424930131966**, leaving one vertex. The smaller seed wins over the former seed 12 because the number of repetitions in the inner row has increased.

Define $\ell=G^{[w(281474976710640)]}(11)$, $r(z)=w^{[w(z)]}(z)$ and $b=w(r(r(\ell)))$. The two applications of $r$ correspond to two required Pair plays. With $b_0$ the [previous reserve](TreeThree/ExtraWidth.lean) and $v$ the actual width after the [compulsory blocks](Fusion.md#six-compulsory-blocks), [GuardWidth.advancement, rich and reserve](TreeThree/GuardWidth.lean) give

$$
w^{[w(b_0)+1]}(b_0)\le b,\qquad 64b_0\le b,\qquad 64b\le v.
$$

The construction need not be the best way of playing Three. It uses weak game lengths at large inputs whose exact values are also unknown.

## A clock with four children

The [previous clock](Refinement.md#a-nested-clock) let the input select the number of blocks of digits. The new clock also lets it select the number of groups of blocks. For $a(m,n,i)=\omega^2m+\omega n+i$, [CubeIndex](comparison/CubeIndex.lean) gives

$$
\begin{aligned}
F_{a(m,n+1,0)}(x)&=F_{a(m,n,x)}(x),\\
F_{a(m+1,0,0)}(x)&=F_{a(m,x,0)}(x),\\
J(x)&=F_{a(x,0,0)}(x).
\end{aligned}
$$

1. [CubeLine](comparison/CubeLine.lean) gives each group marker four children. Three are copies of the same ternary tree holding tags. The fourth continues to the next marker. A four-child node cannot embed in a tree with at most three children at every vertex. Equal group counts therefore force alignment. At the first differing digit, the previous ternary and binary tests prevent an embedding even if later groups change length.
2. [CubeCost](comparison/CubeCost.lean) uses an initial eight-child clock to buy $1000x^4$ vertices of allowance. [CubeBuild](comparison/CubeBuild.lean) proves by induction on the three indices that, for $x\ge1000$, the original allowance $\mathrm{coreCost}+1000(x+10)$ suffices for more than $J(x)$ moves with both registers fixed.
3. [Cube.pay](comparison/CubeEngine.lean) gives $F_5(p)+1000J(y)\le J(p+y-20)$ for $p\ge1000$ and $y\ge20$. The [simulation](comparison/Diagonal.lean) uses this to pay for the next instruction and start another clock. At each input the new guaranteed output strictly exceeds that of [Square](comparison/Square.lean). The starting cost remains $1010410+2133x$.

Friedman's [Lemma 5.5](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/LongFinSeq98-2f0wmq3.pdf#page=36) already aligns word blocks by separator counts. His [2006 spine construction](https://fomarchive.ugent.be/2006-March/010260.html) encodes words in trees and pays for increased size. Here the quantitative issue is the starting allowance inside the two registers and its transfer to $Z$.

## Computing the lower endpoint

Keep [the finishing function](Fusion.md#fitting-the-calculation-between-the-opening-and-the-finish) $B$ and let $d$ be the actual two-branch duration. The unknown input to $B$ is $5+v+d$. Define

$$
K=\left\lfloor(10+60b-1010410)/2133\right\rfloor,\qquad
C=\max_{1\le x\le K}\mathrm{Cube.gain}(x).
$$

Let $e_0$ be Refined.base, and let $A$ be [ExtraWidth.extend](TreeThree/ExtraWidth.lean) followed by $4b$ more applications of WidthBoost.jump. [Fresh.early](comparison/Fresh.lean) proves

$$
e=\max(A,e_0+4b,5+60b+C)<5+v+d .
$$

For the third entry the reserve pays every input through $K$, so $C<d$. The first two use the separate jump estimate and the old maximum. Write $\mathrm{last}(z)$ for the greatest index with score at most $z$ in the range used here. Then

$$
L=S(\mathrm{last}(B(e))+1).
$$

The [rounding proof](TreeThree/ScoreRun.lean) converts the $4b$ extra turns to $b$ applications of the score. A larger intermediate output alone could round to the same final score.

## Two smaller estimates from the ordinal calculation

We can pay for a faster-growing function of the turn by which the initial resets have occurred. Inverting this stronger inequality lowers the maximum length of the ordinal expression needed. The second step also needs one fewer call at $S_3$.

The notation in this section is local to [Compact](comparison/Compact.lean), [Trim](comparison/Trim.lean) and [TrimSeed](comparison/TrimSeed.lean).

    T_r = f_{S₃}^[r] (3)
    B(i) = f_7(max(8192,i+32))
    G(i) = f_6(max(8192,i+32))
    D(y) = f_y(y) = f_ω(y)
    K(y) = D^[y] (y) = f_{ω+1}(y)
    J(i) = D^[i+1] (8192)
    L(i) = K^[i+1] (8192).

The first identity for D uses the standard ω[n] = n rule. The finite levels of the two systems in TreeBounds coincide. The different turn bounds are

| Module | Largest admissible i | Turn |
|---|---|---|
| Compact | B(i) ≤ T₄ | u₀ |
| Trim | B(J(i)) ≤ T₄ | u₁ |
| TrimSeed | B(J(L(i))) ≤ T₃ | u₂ |

Each maximum is computed by bounded bisection of monotone natural functions. The proofs give J(u₁) ≤ u₀ and L(u₂) ≤ u₁. For any one of these turns u, put

    C(u) = M(S₃ + S₀, G(u))
    V(u) = min { f_{C(u)}(x) | B(u) ≤ x ≤ f_{C(u)}(B(u)) } − 1.

Here M is the maximum ordinal strictly below its first argument that has a spelling within the given length. The minimization is over inputs to an explicit hierarchy function. The bound $f_a(x)>x$ on positive inputs gives the same minimum over all x ≥ B(u), even without a global monotonicity theorem. Put V_j = V(u_j) and P(x) = TreeThree.Bracket.score^[x] (x). The checked results include

    TREE(3) ≤ V₂ < V₁
    P(V₂) ≤ V₁
    P(V₁) ≤ V₀
    P(P(V₂)) ≤ V₀.

### How the shorter expressions arise

1. In Trim, for y ≥ 8192 the finite successor rule gives B(D(y)) ≤ f_{y+1}(y). For S₀ < a ≤ S₄, a charge B(J(i)) ≤ x therefore implies B(J(i+1)) ≤ f_a(x). At turn zero two calls at S₃ suffice.
2. In TrimSeed, for n ≥ 3 every standard limit instruction from an ordinal greater than ω+3 lands at or above ω+3. This follows by cases on the standard sequence graph. Sums retain a prefix at least ω and a tail at least 3. A positive index in a Veblen row gives an epsilon number. In a successor pivot the three iterations from any initial argument reach at least ω+3. The checked counterexample (ω+ω)[3] = ω+3 rules out strengthening the uniform claim to any larger finite offset ω+m. It does not preclude a different comparison at a higher limit.
3. This gives f_{ω+3}(x) ≤ f_a(x) for S₀ < a ≤ S₄ and x ≥ 3. Four K iterations fit below f_{ω+3}(x). At x = 3, K(3) ≥ 8193. For x ≥ 8192 and i < x, three K iterations cover B(J(K(i))). Consequently the initial charge B(J(L(0))) fits in one call at S₃. Each subsequent step from a paid turn covers the next charge.
4. The initial-segment induction uses the same access and payment lemmas as Sharper. Its conclusion after k resets is payment at T_{2+k} in Trim or T_{1+k} in TrimSeed. Since k ≤ 2 where the estimate is needed, inversion gives the stated turn bounds.
5. At each improvement the reduced access budget plus four is at most the previous turn. This leaves room for the new ordinal and two successor operations in the previous spelling bound. The resulting access comparison, applied at an input minimizing the previous estimate, gives the stated score-iteration separation. Global ordinal monotonicity is never assumed.

## Two smaller estimates from the local games

Here we calculate an upper bound by asking how much play a proposed value would fund. An unaffordable proposal rules itself out. The notation in this section follows the [local Lean proof](TreeThree/TaxLeapFinal.lean).

Let N be uppercase TREE(3). Let S denote Bracket.score, R denote DoubleTax.rate, and C_d(x) denote TaxNext.charge d x. Let H_d(f,x)=Hyper.op 40 d f x. An exponent in brackets denotes iteration. For a monotone noncontracting charge c with c(0)=0 define

    B(c,b) = S(last(back(c,b))).

Here back(c,b) is the largest input whose charge fits under b, and last(u) is the largest score index with score at most u on the range used here. The two ceilings are

    c₁(x) = C_floor(sqrt(max(40,x))/4)(x)
    I(x)  = C_x(x)
    G(x)  = max(3x+1,I(max(40,x)))
    k(x)  = floor(sqrt(x)/16)
    c₂(x) = R(H_k(x)(G,x))
    A₁    = B(c₁,DoubleTax.high)
    A₂    = B(c₂,DoubleTax.high).

In c₂ use depth k(x) throughout one outer evaluation. Each call of G then chooses the inner depth again from its own argument. For the arithmetic versions replace only DoubleTax.high by DoubleTax.arithmeticHigh. Neither arithmetic expression invokes an unknown game maximum.

Write A₀ for TaxNext.high and b₀ for SafeBound.base. The verified separation is

    N ≤ A₂ < A₁ < A₀
    S^[A₂] (A₂) ≤ I^[I(A₂)] (A₂) ≤ A₁
    C_b₀^[C_b₀(A₁)] (A₁) ≤ A₀.

In the second line one may strengthen the middle expression to F^[F(A₂)] (A₂), with the *fixed* function F(y)=H_(k(A₂)−1)(G,y). This keeps all but one of the new outer levels. All three comparisons also hold with each ceiling replaced by its arithmetic counterpart and b₀ replaced by TaxNext.depth. The older TaxNext.depth is the tower-of-twos function applied 256 times starting at 256.

### How to pay for the deeper calculation

1. [TaxLeapPlan](TreeThree/TaxLeapPlan.lean) pays for a variable seed. Previously the seed n had to fit in peak 8 Low. The new replay starts at 8+3n, which funds n via SafeGrowth.ramp. Each promotion pays another 3n. If 21≤n and d<n, the older promotion price is at most 2^(n−1)e. The extra 3n fits in another 2^(n−1)e because e≥3. Thus the original growth estimates work at any finite seed, with the seed chosen as a function of the available allowance.
2. [TaxLeapJump](TreeThree/TaxLeapJump.lean) proves a general estimate for the first operation built from a fast f. At x≥40, more(40,f,x) dominates f^[f(x)+2] (x). Combining it with DiagonalNext.bigger shows that one higher depth pays the former charge at x, including its square-root repetition count. Two higher depths pay the former charge iterated its own value plus one more application for rounding.
3. [TaxLeapBudget](TreeThree/TaxLeapBudget.lean) takes d=floor(sqrt(x)/4), n=d+2 and four calls at depth d+1. Their total price is at most 16d²≤x for d≥40. The first reaches x+1. The second covers the entire charge C_d(x). The last two pay the rate and tax needed for TaxNext.recover. The actual N is large enough that d≥b₀+2. [TaxLeap](TreeThree/TaxLeap.lean) inverts this inequality and proves the first separation.
4. [TaxLeapGuard](TreeThree/TaxLeapGuard.lean) and [TaxLeapGuardPlan](TreeThree/TaxLeapGuardPlan.lean) repeat the construction using the tag with a blue root and a *single* green descendant. The smallest game starts from a lone blue vertex. Everywhere in the finite levels the larger tag with a blue root and two green vertices in a chain is absent. A new green root cannot serve as the root of that forbidden blue pattern, so this guarantee survives an arbitrary finite branching degree.
5. [TaxLeapDiagonal](TreeThree/TaxLeapDiagonal.lean) uses the reserved larger tag to isolate each inner replay. At current argument y set T(y)=Hyper.op (y+40) (y+1) gain (y+40). Two runs of the inner plan cost 4y²+43y+474. The first gives T(y) and the second covers the next price. Hence the replay J(x)=T^[x] (0) needs only 512 extra vertices in the game avoiding stop₀(tag 2). It dominates I(x) for x≥b₀. This single J is itself eligible to start an outer plan of arbitrary finite depth.
6. [TaxLeapDouble](TreeThree/TaxLeapDouble.lean) compares the arithmetic seed G with J above b₀. The seed transfer goes first from 40 to b₀ without changing G, then from b₀ to n with G replaced by J. At d=k(x), n=d+2, five outer calls at depth d+1 cost at most 256d²≤x for d≥40. The first reaches x, the second covers H_d(G,x), the third covers c₂(x), and two calls remain to pay the older recovery costs.
7. [TaxLeapFinal](TreeThree/TaxLeapFinal.lean) inverts c₂ on the score grid. The comparison uses two additional applications of the previous charge to cover score rounding. Its stronger separation retains the whole outer row at depth k(A₂)−1.

## Combining the upper bounds

Use $V_2$ for the new ordinal ceiling and $A_2$ for the new local one. Define

$$
U=S(\mathrm{last}(\min(A_2,V_2))).
$$

Both ceilings are at least $N$. The function $P$ is monotone. Each calculation above shows that applying $P$ twice to its own ceiling stays under its old ceiling. Hence $P(P(U))$ is at most the old minimum. Since it already ends on a score, the old rounding operation preserves this comparison. This proves [Fresh.upperGap](comparison/Fresh.lean). The proof never has to decide which new ceiling is smaller.

## Comparison with the December family

Given any rule $h$, make a new rule $\mathcal I(h)(y)=h^{[y]}(y)$. Put $P=\mathcal I(S)$, $Q=\mathcal I(P)$ and $R=\mathcal I(Q)$. Let $c=C(u_2)$ and $X=B(u_2)$ from the ordinal calculation. [Iteration.uniform and fixed](comparison/Iteration.lean) give

$$
R^{[f_{c+1}(x)]}(U)<f_a(x)\quad (x\ge X,\quad c+2\le a\le D),\qquad
R^{[U]}(U)<f_D(x)\quad (x\ge X).
$$

In particular this holds for every $x\ge T_3$, including the [six-call family](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=63). The stronger comparison concerns the same $U$.

For $y\ge10$, [ScoreCost.diagonal](comparison/ScoreCost.lean) bounds the score by $f_\omega(y)$. Three repetitions of the construction give $R(y)\le f_{\omega+3}(y)\le f_c(y)$. With $m=f_{c+1}(x)$ and $U<f_c(x)$, compare the two sequences one step at a time. Use monotonicity on the score side and [Sharper.gain](comparison/Sharper.lean) on the structural side to obtain

$$
R^{[m]}(U)\le f_c^{[m]}(f_c(x))<f_{c+2}(x)\le f_a(x).
$$

The last comparison uses the access budget in [TrimSeed.second](comparison/TrimSeed.lean). This avoids assuming monotonicity of $f_c$ in its argument.

## What remains

The immediate obstacle is the length of Three at $844424930131967$. A [counting formula for the suffix](Counting.md) still depends on the preceding choices. Neither endpoint determines these choices or evaluates the other compulsory blocks. The [review notes](PRIOR_ART.md) describe related work and why comparisons with other growth conventions need further proof. No claim of priority is made.
