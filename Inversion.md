# An upper bound from repeated endgame inversion

> [Nested replays](Hyper.md) have since raised the lower endpoint from $L_1$ to a new value. [HyperFinal.interval](TreeThree/HyperFinal.lean) keeps the upper endpoint $U_2$ proved here.

**The upper endpoint has fallen again.** Let $T(n)$ be a tower of $n+1$ twos. Starting at $x$, apply $T$ successively $x$ times. Call this whole calculation $D(x)$. A second application $D(D(x))$ uses the much larger input $D(x)$ as its repetition count.

Let $K=T(65537)$, a tower with 65,538 twos. Starting with the new upper bound, repeat the entire calculation $D$ for $K$ rounds. Even that result lies below the preceding project upper bound.

| Endpoint | Expression |
|---|---|
| Older four-label ceiling | $S(B)$ |
| [Preceding ceiling](ExtraCap.md) | $U_1=S(B-c_7)$ |
| Current ceiling | $U_2=S(I^{[K]}(B))$ |

Here $B$ is [FourLabels.top](TreeThree/FourInterval.lean), $S$ is the [endgame score](TreeThree/Bracket.lean), and $I(b)$ is the largest $x$ satisfying $S(x)+5\le b$ on the range used. Superscript $[k]$ means successive applications. In Lean $I(b)$ is `Bracket.last (b-5)`, computed by bisection. The lower endpoints $L_0,L_1$ are defined in [the preceding comparison](Interval.md). The complete [CapFinal.interval](TreeThree/CapFinal.lean) is

$$
 D(L_0)<L_1\le\mathrm{TREE}(3)\le U_2,\qquad
 D^{[K]}(U_2)<U_1<S(B).
$$

This compares expressions symbolically. The upper bound is still based on a relaxation of the game. How far it lies from the true maximum and its priority in the literature are unresolved.

## Where the number of repetitions comes from

Let $W$, $v$ and $u$ denote the starts of the one-colour, binary and comb phases. Write $P(t)$ for the first unused turn after the longest nonbinary block starting at $t$, and $Q(t)$ for the analogous binary noncomb block. Thus $v=P(W)$ and $u=Q(v)$. The exact endgame theorem gives $\mathrm{TREE}(3)=S(u)$.

The [extra turn](ExtraCap.md) is available in the upper estimate. In particular, [Narrow.shiftedLimit](TreeThree/Narrow.lean) and monotonicity give $Q(P(W+1))\le B$. The main new step is to amplify the difference between $P(W)$ and $P(W+1)$.

| Preliminary trees | Initial allowance inside the extra branch | Guaranteed increase in $P$ | Complete groups of four |
|---:|---:|---:|---:|
| 2 | 3 | 8 | 2 |
| 4 | 5 | 64 | 16 |
| 5 | 6 | 262,144 | 65,536 |
| 7 | 8 | $4T(65537)$ | $T(65537)$ |

The figures are guaranteed gains. The [four](TreeThree/HighInsert.lean), [five](TreeThree/HighTriple.lean) and [seven](TreeThree/HighExtra.lean) preliminary trees are successive improvements to the [two-tree construction](TreeThree/ExtraCapGainRoot.lean). The calculations use the first unused turn after playing the descending comb layers, written $\operatorname{close}(s)$. For $s\ge6$ this equals $S(s)+1$. [CapHeight](TreeThree/CapHeight.lean) proves the last two numerical formulas. In particular the three-fork layer at allowance eight ends at turn 65,540, so the tower index is $65540-3$.

## Constructing the seven trees

Start with a longest nonbinary block at allowance $t\ge13$. Its first tree $X$ uses all $t$ vertices. Otherwise one could insert a new parent over $X$ before playing $X$ itself. Any later target admitting the new tree would already admit $X$.

Construct three trees $B',D',C'$ that each contain $X$, with the same number of children at the root as $X$. Their size increments are $3,3,2$. No child contains $X$. None of the three fits into $X$ with just one extra binary child at the root, and $B'$ does not fit into $D'$.

* **A largest child has at least two vertices.** Add three leaves to that child's root for $B'$, a leaf and a two-vertex path for $D'$, and two leaves for $C'$. Each modified child is nonbinary and larger than every original child. The arity difference separates the first two. [Branch proof](TreeThree/HighTripleBranch.lean).
* **Every child is a leaf.** Replace a leaf by a ternary star for $B'$. Extend two leaves into edges for $C'$. For $D'$, extend one more remaining leaf in a two-vertex extension. The proof only needs the existence of a remaining singleton and a bound of three on the new child sizes. [Leaf proof](TreeThree/HighTripleLeaf.lean).

For a tree $Y$ let $Y^+$ mean adding a leaf at its root. Play the trees in this order.

| Position | Tree | Extra vertices over $X$ |
|---:|---|---:|
| 1 | A new parent over $X$ | 1 |
| 2 | Two leaves added at the root of $X$ | 2 |
| 3 | $B'$ | 3 |
| 4 | $(D')^+$ | 4 |
| 5 | $D'$ | 3 |
| 6 | $(C')^+$ | 3 |
| 7 | $C'$ | 2 |

The [leaf-removal lemma](TreeThree/HighExtra.lean) explains the two new insertions. If two roots have equal arity and a comparison uses a newly added target leaf, one original target branch was unused. Redirect the source leaf there. Thus adding this leaf cannot create the prohibited comparison. Matches below the root are also covered.

There is now room for $X$ with one additional branch taken from a binary game starting at allowance eight. The original branches cancel in any comparison of two such trees. After the binary game, resume the original block including $X$. Every inserted tree is larger than $X$ and contains it, so none embeds in $X$ or in anything that follows it. Counting the one-unit initial shift, seven preliminary trees and binary game proves $P(t+1)\ge P(t)+4K$.

## Inverting the gain

[LowFork.step](TreeThree/LowFork.lean) gives $Q(s+4)\ge4+\operatorname{close}(Q(s))$. Each four additional turns therefore pay for the operation $A(x)=S(x)+5$ once. Monotonicity and the preceding comparison give

$$
 A^{[K]}(u)\le Q(v+4K)\le Q(P(W+1))\le B.
$$

[CapIter.recover](TreeThree/CapIter.lean) inverts that inequality and checks that $A^{[K]}(I^{[K]}(B))\le B$. Put $a=I^{[K]}(B)$. The [growth theorem](TreeThree/ScoreGrowth.lean) implies $D(S(a))<S(S(a)+1)$ for $a\ge10$. Iterating with $S(x)+1$ instead of $S(x)+5$ leaves a strict margin larger than $a$ after at least two rounds. Since [CapPeel.credit_le](TreeThree/CapPeel.lean) proves $c_7\le u\le a$, this margin also covers the previous subtraction of $c_7$. [CapIter.compare](TreeThree/CapIter.lean) proves the claimed comparison with $U_1$.

[CapFinal.phases](TreeThree/CapFinal.lean) also gives a smaller ceiling for $u$, a ceiling at least $4K$ below the four-label estimate for $v$, and a ceiling for $W$ no higher than the preceding one. A strict reduction of that last ceiling compared with the immediately preceding estimate is not claimed.

## Limits and next test

A possible further extension would insert more than one branch type before resuming each modified tree. The leaf-removal lemma works because a leaf fits into any unused child. A two-vertex branch may have only a singleton available there. A proof would need a stronger argument about the particular modified children. No further gain is assumed.

To reproduce the formal result, source `env.sh` and run `lake build TreeThree.CapFinal`. The project-wide [audit](Check.lean) checks the combined theorem and intermediate constructions.
