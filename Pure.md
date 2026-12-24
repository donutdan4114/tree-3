# A stronger lower bound from a green side game

**Theorem.** Let $L$ be this project's [previous lower bound](Hyper.md), including the endgame. Let $R_0(x)$ be a tower of $x+1$ twos. Write $f^{[m]}(x)$ for $m$ successive applications of $f$ starting at $x$, and put $R_{j+1}(x)=R_j^{[x]}(x)$. The improved lower bound $L'$ satisfies

$$
\boxed{L+R_{4+2^{999}}(L)< L' \le \mathrm{TREE}(3)\le U.}
$$

[PureFinal.fixed and interval](TreeThree/PureFinal.lean) formalize the result. At this step $U$ was the [inversion ceiling](Inversion.md). The [next interval](TreeThree/TwinInterval.lean) retained this lower bound with a [smaller ceiling](Ceiling.md). [Repeated.comparison](Repeated.md) then strictly improved both endpoints. This comparison is internal to the project. The expressions use a one-colour game maximum. Neither the exact value nor priority over other work follows.

## What changed?

A lower bound comes from exhibiting enough legal moves. Each move also raises the allowance for every move after it by one vertex. We can now insert a whole one-colour game into a previously unused part of the construction. **Three extra moves already pay for four more applications of the largest operation in the preceding proof.** The first application reaches at least $L$. The other three suffice for the comparison.

For scale, $R_0(3)=65{,}536$. The second step in $R_1(3)$ builds a tower of 65,537 twos. The third step builds a tower whose height is one more than that result. The index $4+2^{999}$ here counts how many times we turn the entire previous rule into a new rule.

The proof actually gives a stronger statement. Put $n=$ `SafeBound.base`, the count from [HighFan](TreeThree/HighFan.lean) minus seven. Write $w(x)$ for the maximum length of a one-colour game with first allowance $x+1$, increasing by one each move. Our guaranteed count $C$ before the final one-colour block satisfies

$$
n\ge 2^{999},\qquad L+R_{4+n}(L)+10\le C,\qquad
C+w(C)\le L'\le\mathrm{TREE}(3).
$$

The first inequality comes from [PureBudget.reserve](TreeThree/PureBudget.lean). The level comparison uses [PureLevels.identify and mono](TreeThree/PureLevels.lean) at a positive input. The two counts $L$ and $L'$ are the projected bounds in [HyperFinal.current](TreeThree/HyperFinal.lean) and [PureFinal.lower](TreeThree/PureFinal.lean).

## The insertion

Write $G(T_1,\ldots,T_k)$ for a green root with the indicated children. Let $z$ be the unused four-vertex pattern in either [opening](Eight.md). After the first four trees, the [ten preliminary trees](TreeThree/T5WideFront.lean) occupy turns 5 through 14. This construction only needs to produce a legal play. The theorems forcing the opening of an optimum impose no extra condition on a lower-bound witness.

Previously, turn 15 began a game of trees $G(z,A)$ with $A$ avoiding both four-vertex patterns. Insert trees of the form

$$
G(z,G,X)
$$

first, where the middle $G$ is a leaf and $X$ is an entirely green tree. This adds six vertices to $X$, so a one-colour game starting at nine vertices fits on turn 15. Its length can be $k=w(8)$.

* An embedding between two inserted trees must respect the large blue-rooted branch. After removing it, a common green leaf can be cancelled. An embedding of the images therefore implies an embedding of the original green trees.
* The earlier blue-rooted tree and the tree with two green ancestors over $z$ cannot enter the insertion. Among the remaining preliminary trees, those with exactly two side branches need blue on a side. The others need at least three side branches.
* An inserted tree cannot enter the following $G(z,A)$. A root match has too few children. A dive into $A$ would put $z$ inside $A$, and a dive into $z$ fails by size.
* The later common game avoids $z$ entirely. No inserted tree enters that game either.

[WidePure.reflect, separate, noWrap and wide](TreeThree/WidePure.lean) check all these comparisons for unordered children, moving roots and colour- and meet-preserving embeddings. In particular, a root-count argument alone would miss the dives.

## Exact lower-bound recipe

Use $e=$ `SafeBoost.early`, the [old guarantee with first allowance ten](TreeThree/SafeBoost.lean). Let $g(x)=w^{[x]}(1)$. Write $P_d$ for the [nested replay operator with fixed seed $n$](Hyper.md#depth-and-vertex-cost), $f=P_n(g)$, and $c=3(n+3)^2+(n+3)+17$ for its vertex cost.

| Quantity | Formula | Lean name |
|---|---|---|
| Inserted moves | $k=w(8)$ | `width` |
| Blue side game | $m=g^{[\lfloor k/3\rfloor]}(e)$ | `side` |
| Full side game | $a=m+w(m+9+k)$ | `allowance` |
| Number of deepest replays | $r=\lfloor(7+k+a)/c\rfloor$ | `rounds` |
| Count through blue | $C=14+k+a+f^{[r]}(n)$ | `count` |
| Projected lower bound | $L'=\mathrm{score}(\mathrm{startU}(C))$ | `lower` |

All names in the last column belong to [PureFinal](TreeThree/PureFinal.lean). The projections use [HyperWindow.project](TreeThree/HyperWindow.lean). Each group of three spare vertices permits [one application of $g$](TreeThree/SafeGrowth.lean) to the blue side game. The green continuation then uses the [allowance earned by those moves](TreeThree/SafeCredit.lean). The final blue game begins with $15+k+a$ vertices. Its seed needs eight. The difference pays for the $r$ replays by [Hyper.global](TreeThree/HyperPlay.lean).

## Why four more replays suffice

Put $a_0=e+w(e+9)$ and $r_0=\lfloor(7+a_0)/c\rfloor$ as in the earlier bound. Since $k\ge3$, at least one application of $g$ fits before appending the green continuation. [PureBudget.creditPlus](TreeThree/PureBudget.lean) bounds its effect using $c\le2^n$ and the growth of $g$ on inputs at least $n$. It gives $a\ge a_0+4c$, hence $r\ge r_0+4$.

For the first extra replay, let $X=f^{[r_0]}(n)$ and $C_0=14+a_0+X$. [PureBudget.seed, budget and paid](TreeThree/PureBudget.lean) give

$$
C_0\le g(X),\qquad
\mathrm{startU}(C_0)\le C_0+w(C_0)+1,\qquad
L\le g^{[5]}(X)\le f(X).
$$

The middle comparison matters because the old lower bound includes the entire endgame. It uses the attainable nonbinary, binary and comb continuations and the inverse score estimate. The final comparison uses [HyperBridge.scoreWeak](TreeThree/HyperBridge.lean) to control the score at that budget.

For the other three replays, [PureLevels.reach](TreeThree/PureLevels.lean) proves for every $d\ge0$, $y\ge20$ and $x\le y$ that

$$
y+R_{4+d}(x)+10\ \le\ (P_d(g))^{[3]}(y).
$$

At depth zero, [PureGrowth.growthAt](TreeThree/PureGrowth.lean) bounds the left side by $g(g(y))$. This follows by bounding one application of $t\mapsto t+w(t)+10$ with two applications of $w$ and using the earlier [third-level iteration estimate](TreeThree/HyperFinal.lean).

For the induction, write $p=P_d(g)$ and $q=P_{d+1}(g)$. Starting at $n$, the first $y$ applications of $p$ reach at least $n+20y$. Each further group of three applications pays for another use of $R_{4+d}$. Thus $y+3x$ applications suffice. Since $q(t)\ge3t+1$ for $t\ge20$, we have $y+3x<q(q(y))$. [HyperCompare.spend](TreeThree/HyperSpread.lean) bounds those $y+3x$ applications of $p$ starting at $n$ by $q(q(q(y)))$. This proves the next level without changing the seed.

Take $d=n$, $x=L$ and $y=f(X)$. [PureFinal.distance](TreeThree/PureFinal.lean) completes the comparison. The proof uses only four extra repetitions in this estimate. The formula for $C$ uses all the repetitions the insertion pays for.

## Verification and limits

Run [the repository checks](README.md#reproduce-the-verification). Start with [PureFinal.fixed](TreeThree/PureFinal.lean) for the explicit comparison, then follow [PureLevels](TreeThree/PureLevels.lean) for the arithmetic and [WidePure](TreeThree/WidePure.lean) for the legality argument. A specialist review should check the embedding convention, the indexing of $w$, and the transfer from the blue block to the projected bound. The numerical size of the gap to TREE(3) remains unknown.
