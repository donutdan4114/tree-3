# Resetting both depth and dimension in TREE(3)

**The lower bound increases.** The [previous construction](GraftVectors.md) could start a new list of counters as long as the current input. Now a single counter can run a whole list of its own, and each new phase can choose how many levels of lists to use. The first phase alone covers the previous reserve. There are another 140,737,488,355,320 phases.

Let $S$ be the [endgame score](TreeThree/Bracket.lean), $L_0$ the previous global lower bound (VectorClock.low), $L_*$ the new one (NestClock.low), and $U$ the [unchanged upper bound](Shift.md). Brackets in a superscript denote iteration. [NestClock.separation](comparison/NestClock.lean) gives

$$
 S^{[b]}(L_0)<L_*\le\mathrm{TREE}(3)\le U,\qquad
 S^{[U]}(U)\le\mathrm{Fresh.high}.
$$

Here $b$ is the new reserve defined below. The inequalities compare expressions involving weak tree functions. We cannot evaluate those functions at the inputs needed here or estimate the distance to the optimum.

## The input and the rate

Use unordered children and moving-root injective colour- and meet-preserving embeddings. The original uppercase budget is $i$ vertices on turn $i$. The first unresolved [Three game](Trio.md) plays unordered triples of monochrome trees, each of size at least three. The budget for their total size starts at $t$ and rises by one per move. No earlier triple may embed into a later triple under any matching.

Let $w(x)$ be the maximum length of the monochrome game with first allowance $x+1$. Use

$$
 x=281474976710652,\quad a=x+1,\quad N=w(x),\quad t=3x+11=844424930131967.
$$

The [guarded construction](Graft.md) takes the first tree $A$ of a longest weak play of length $N$. It has size $a$. Keep the preliminary play, two unary parents over each tag and all $N$ original rows. Insert the new play **between** the preliminary play and those rows. The available allowance there is $t_0=t+1+w(3)=6a+10$.

Start with the same row update $G(z)=w^{[w(z)-1]}(z)$ and seed $s=G(10)$. Define

$$
\begin{aligned}
 V(g,0,z)&=g(z),&
 V(g,d+1,z)&=V(g,d,\cdot)^{[z]}(z),\\
 H_0(z)&=G(z),&
 H_{i+1}(z)&=V(H_i,z,z),&
 \Phi(z)&=H_z(z).
\end{aligned}
$$

For example $V(g,1,z)$ applies $g$ exactly $z$ times. At dimension two there are $z$ groups. Each group takes the current input as its own repetition count. $H_1$ is precisely the previous diagonal $K$. The new phase starts with as many levels as its input. Each time it enters a lower level it can choose a fresh dimension there. [NestGrowth](TreeThree/NestGrowth.lean) proves monotonicity and $K^{[z]}(z)\le\Phi(z)$ for $z\ge2$.

## Separating all levels on one root

Write $P_j$ for an end-rooted path with $j$ vertices, $\tau$ for a leaf, $U_1$ for a unary parent and brackets for a new root with the indicated children. A coefficient inside brackets means a number of copies. Use the six-vertex marker $Q=[P_3,P_2]$. For $i,h\ge0$ consider

$$
 X(i,h)=U_1^i[P_{h+2},\tau],\qquad
 Y(i,h)=[(i+1)P_2,(h+1)\tau].
$$

Choose one family $C$ for the whole construction. If the three-leaf star embeds in $A$, take $X$. Its trees have at most two children at every vertex. Otherwise take $Y$. A binary tree entering a tree of height three has at most seven vertices, whereas $a\ge8$. Thus every letter avoids $A$. The marker avoids $A$ by size, and it cannot enter either family. It needs two nonleaf children at one vertex in $X$, or four vertices in a chain in $Y$.

Each $C(i,h)$ receives $C(i,0)$. No letter of a lower level can receive this test. In $X$ the unique fork needs at least $i$ proper ancestors. In $Y$ the test needs $i+1$ separate nonleaf children. At a common level, a higher index cannot enter a lower one by size. These facts hold for arbitrarily large resets. See [NestLetters.alphabet](TreeThree/NestLetters.lean).

Add the counters as extra children at the root of $A$. Within a level of dimension $d$, use the letters indexed by $d-1,\ldots,0$. At a coordinate entered with input $v$, hold $v-1$ copies while running the lower coordinates, then $v-2$ copies while running them again at the new input, and so on down to zero. At dimension zero call the next lower level, or play a Pair row if there are no levels left.

To compare two different rows, take the first changed coordinate. Count children receiving its letter. All original children of $A$ and all earlier coordinates contribute equally. Later coordinates cannot receive the letter, even following a change of dimension. The earlier row has strictly more hits and so a child injection is impossible. [VectorTag.counts](TreeThree/VectorTag.lean) justifies this test through the padding. [NestFill](TreeThree/NestFill.lean) maintains the exclusions and [NestRun.digits and stages](TreeThree/NestRun.lean) implement the recursion. The same test with $Q$ separates phases.

## Paying for all resets

A [Pair row](TreeThree/VectorRun.lean) at allowance $3z+7$ provides at least $w(G(z))$ moves. Its triple charge is $3a+10+3z$ plus the total size of the extra children. Put

$$p=a-10=281474976710643,\qquad q=\lfloor 3p/6\rfloor=140737488355321.$$

Start at input 10 with $q$ copies of $Q$. This costs $3a+40+6q=t_0-3$. Follow with $q$ phases carrying $q-1,\ldots,0$ copies of $Q$. Keep one extra tip in every phase to ensure a proper enlargement of $A$ even when all counts vanish.

At current input $z\ge s\ge32$, the number of levels, dimensions and multiplicities are each bounded by $z$, since all updates are inflationary. The letter size is at most $2i+h+4\le4z$. [NestCost](TreeThree/NestCost.lean) reserves $6q+1+4(z-i)z^3$ vertices for the extras with $i$ levels left. Partway through level $i$, with $d$ coordinates to go, use the reserve for $i+1$ levels plus $4(z-d)z^2$. One more coordinate costs at most $4z^2$. These allowances increase with the current input, and at the bottom

$$4z^4+3z\le 2^z\le w(z).$$

The preceding row alone supplies this much at its updated input. This pays for the whole reset even across phases. [NestRun.launch, bound and actual](TreeThree/NestPlay.lean) give

$$
 \ell=G^{[N]}(\Phi^{[q]}(s)),\qquad
 4\ell+6\le\mathrm{TrioMore.triple}(t).
$$

The last $N$ calls come from [VectorPlay.insert](TreeThree/VectorPlay.lean). The construction supplies a long legal play. It gives no rule requiring an optimum to follow these choices.

## Why the global lower bound moves

Let $r(u)=w^{[w(u)]}(u)$ and $b=w(r(r(\ell)))$. The old reserve $b_0$ used $K^{[p]}(s)$ in place of $\Phi^{[q]}(s)$. Set $y=K^{[p]}(s)$. Since $s\ge N+5$ and $s\ge p+1$, [NestWidth.previousBank and firstPhase](TreeThree/NestWidth.lean) give

$$
 b_0\le G^{[N+5]}(y)\le K(y)\le K^{[s]}(s)\le\Phi(s).
$$

Two applications of [PrefixWidth.pairSteps](TreeThree/PrefixWidth.lean) and one more call cover the old final reserve after its $N$ rows. A single vector coordinate at input $y$ can already run $G$ at least $N+5$ times. Monotonicity and the remaining phases now yield

$$
 \Phi^{[140737488355320]}(b_0)<b,\qquad 64b_0\le b,\qquad 64b\le\mathrm{Trio.wide}.
$$

The larger reserve improves **both** candidates for the global lower bound.

* In the local calculation, keep the previous extension and apply [WidthBoost.jump](TreeThree/WidthBoostMath.lean) another $4b$ times. [NestWidth.budget and capacity](TreeThree/NestWidth.lean) check that the full sum of charges fits. The base increases by at least $4b$.
* In the comparison calculation, take $5+60b$ plus the largest guaranteed Cube gain among positive inputs up to $\mathrm{Ladder.funded}(9+60b)$. This range includes the previous one. The gain cannot decrease and $60(b-b_0)\ge4b$. [NestClock.possible](comparison/NestClock.lean) checks the simulation fee.

Let $m$ be the larger new candidate. The increase of at least $4b$ survives taking the maximum. The resulting endpoint is $S(\mathrm{last}(\mathrm{finish}(m))+1)$ using [PhaseBudget](TreeThree/PhaseBudget.lean) and [Bracket](TreeThree/Bracket.lean). [ScoreRun.rounded](TreeThree/ScoreRun.lean) turns this margin into the strict iterated score inequality at the start of this note. See the [pinned comparison](Comparison.md#reproduction) and [transcript](comparison/verification.txt).

## Earlier attempts and checks

**Paper alternative.** Keep the old three-vertex marker $B$ with its opposite path or star family. Put a unary parent over $B$ to obtain a marker $R$ costing four. Use $m=\lfloor3p/4\rfloor=211106232532982$ down to one copies of $R$, one Pair row per count starting at input 10. The first charge fits. Each row earns $w(G(z))$ moves, enough for the next input charge $3G(z)$ in addition to the original allowance. The output $c=G^{[m]}(10)$ would let the old seed use $p+\lfloor w(c)/3\rfloor$ copies of $B$. No later extra child receives $R$, by size or avoidance of $B$. This increases the proposed number of old phases while keeping a single level. The verified result above does not depend on this route.

**Failed extensions.** Both two-index families receive both three-vertex trees. Using the old $B$ as an outer marker therefore loses the strict count after resets. Padding both simple families by arbitrarily many unary parents also fails for a path $A$, since the padding eventually receives it. The broad family $Y$ varies degree at fixed height and $Q$ misses both families. The [tuple proposal](TupleCounters.md) remains separate. No comparison with its full proposed rate is assumed here.

[Small test](tools/nested_letters.py) checks 3,528 directed letter comparisons at $0\le i\le6$ and $0\le h\le5$, enumerates all 1,205 trees through size ten and tests the family choice on those with at least eight vertices. It also checks the initial fee. [Source review](PRIOR_ART.md#nested-counters-with-variable-depth) covers the precedents and remaining questions.
