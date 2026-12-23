# How far did the two ends move?

> This comparison records the first improvement over the four-label ceiling. [Repeated inversion](Inversion.md) lowers the upper endpoint again while retaining the lower endpoint proved here.

**Lean checks a higher lower bound and a lower upper bound for TREE(3).** The comparison here is against the preceding project interval. The exact length, the fraction of it reached by the construction and priority in the literature remain unknown.

Let $T(0)=2$ and $T(n+1)=2^{T(n)}$. For example $T(3)=65,536$. The tower has $n+1$ twos. Write $T^{[k]}(x)$ for $k$ successive applications of this function starting from $x$.

| Quantity | Previous interval | New interval |
|---|---|---|
| Lower endpoint | $L=S(\text{BoostWindow.uLow})$ | $L'=S(\text{DiagonalNext.uLow})$ |
| Upper endpoint | $U=S(\text{FourLabels.top})$ | $U'=S(\text{ExtraCap.refined})$ |

Here $S$ is the [score of the comb endgame](TreeThree/Bracket.lean). The main result is [Narrow.bounds](TreeThree/Narrow.lean).

$$
T^{[L]}(L)<L'\le\mathrm{TREE}(3)\le U',\qquad T^{[c_7]}(U')<U.
$$

To read the left side, start with the whole old lower bound. Build a tower of twos indexed by that number. Use the answer as the next tower index. Repeat for as many rounds as the old lower bound itself. Even that falls short of the new guarantee.

On the right side, start with the **new** upper bound. The tower operation can be repeated $c_7$ times before reaching the old upper bound. In fact [Narrow.upperJump](TreeThree/Narrow.lean) allows any number of repetitions strictly below $2c_7$. The [spare-turn proof](ExtraCap.md) defines $c_0=1$ and $c_{i+1}=1+\operatorname{close}(c_i)$ with the comb recursion in [Cascade](TreeThree/Cascade.lean). Its first terms are $1,3,9$.

## Three earlier quantities also have tighter bounds

The phase starts $W,v,u$ are the turns when the game becomes single-coloured, binary and then restricted to combs. The [phase theorem](Phases.md) gives the precise definitions. A comb is a binary tree in which no vertex has two children that both have descendants. At $u$ the remainder can be evaluated exactly. Finding $u$ is still open.

* The [second diagonal construction](DiagonalNext.md) builds a longer two-colour block. [DiagonalNextWindow](TreeThree/DiagonalNextWindow.lean) propagates this through two growth recursions, retaining the best earlier lower tests. All three floors increase.
* The [grammar calculation](ExtraCap.md) makes one spare move available at the start of the single-colour phase in the **relaxed upper calculation**. A longer ending then fits in the same estimate. This lowers the upper bounds on $W,v,u$ by at least 1, at least 8 and exactly $c_7$ respectively, relative to [FourLabels.windows](TreeThree/FourInterval.lean). [Narrow.ceilings and windows](TreeThree/Narrow.lean) prove the simultaneous inequalities. The true phase starts are unchanged.

## Why a few turns matter

Write $e(t)$ for the first unused turn after processing all initially affordable comb layers with at least three forks. Then $S(t)=4T(e(t)-3)-1$. For $10\le a<b$, [ScoreGrowth.doubleJump](TreeThree/ScoreGrowth.lean) proves

$$
T(T(S(a))) < S(b).
$$

The proof retains the layers with four and three forks. All higher layers preserve a strict increase in the input. At four forks, the Ackermann recursion makes the gap at least five. At three forks, five additional applications of the preceding Ackermann row suffice to push the next **tower index** past $T(S(a))$. Applying the final tower gives the displayed comparison. [ScoreGrowth.many](TreeThree/ScoreGrowth.lean) iterates this argument for any $n<2(b-a)$.

On the lower side, [ScoreGrowth.nextBudget](TreeThree/ScoreGrowth.lean) proves that the new estimated starting turn for the comb game is at least the **entire previous score plus five**. The earlier score plus one is at least twice its starting budget. Together these allow $L$ applications of $T$. On the upper side, $b-a=c_7$ follows from [ExtraCap.margin](TreeThree/ExtraCapGain.lean) and the definition of the refined ceiling.

## Verification and limits

The proofs compare natural-number expressions symbolically. Expanding the integers is unnecessary. The direct lower construction still uses a one-colour maximum. The upper expression uses a terminating recursion on a larger family of codes, which can overestimate the actual game. No estimate here says how much of the gap is left in percentage terms.

Run `lake build TreeThree.Narrow` after sourcing `env.sh`. The [audit](Check.lean) includes both the interval theorem and its underlying comparisons.
