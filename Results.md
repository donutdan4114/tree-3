# TREE(3) · Verified results and the remaining problem

**The exact integer is still unknown in this project.** The main result of this checkpoint eliminates one optimization from the arithmetic formula for TREE(3). The proof also gives a stronger lower bound and an exact structural fact about the decimal digits. All three are checked in Lean. Priority relative to other work has not been established.

## What can now be evaluated

Use Friedman's labelled trees with unordered siblings and root movement. A comparison is a colour-preserving injection that preserves binary meets. Turn $i$ permits up to $i$ vertices. A tree played earlier cannot embed into a tree played later.

Write $b_0=2$ and $b_{i+1}=2^{b_i}$. In [Barstein's preprint, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18) the tower formula for TREE(3) uses three successive endpoints $W,u,h$. After turn $W-1$ the remaining game has one colour. At $u$ only combs remain. At $h$ only combs with at most two forks remain. The preprint's identity is $\mathrm{TREE}(3)=4b_{h-3}-1$.

**Theorem.** Given $u\ge4096$, the following arithmetic calculation gives $h$ exactly. Here $A$ is the Ackermann–Péter function with $A(0,n)=n+1$, $A(m+1,0)=A(m,1)$ and $A(m+1,n+1)=A(m,A(m+1,n))$.

Start with $t=u$. For $m=\lfloor(u-1)/2\rfloor$ down through 3, replace $t$ by

$$
\begin{cases}
t+1 & t=2m+1,\\
2m+1+A(m+2,t-2m-2) & t>2m+1 .
\end{cases}
$$

Call the result $E_3(u)$. Then $h=E_3(u)$. More generally, for every such input turn, the *longest* legal sequence of one-colour combs having at least three forks has length $E_3(u)-u$. The initial fork cutoff stays fixed throughout the recursion.

The proof is in [Optimum.exactComb](TreeThree/Optimum.lean). Its main steps are as follows.

1. A comb with $m$ forks has $m+1$ runs of unary steps. At a fixed fork count, comparison is coordinatewise. Each fork uses two vertices and one further vertex is needed for the tip.
2. [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) proves the sharp length for a sequence of tuples with sum budget increasing by one on each turn. The upper proof adds a slack coordinate, uses compression and a Kruskal–Katona bound on families of subsets, and reduces the problem to decreasing sequences in lexicographic order. The matching construction uses nested loops. Compare [León Sánchez and Ovchinnikov, Proposition 2.3](https://arxiv.org/pdf/1508.07508#page=3).
3. [Interleave.bound](TreeThree/Interleave.lean) limits how much can be gained by interleaving tuples from different classes. A comparison failure supplies a deficient coordinate and its value. Removing that coordinate reduces the dimension for all subsequent visits to that class.
4. If a higher-fork tree occurs after the first $m$-fork tree and is too large to move earlier, [Exchange.postpone](TreeThree/Exchange.lean) constructs a longer play. The odd boundary requires a separate argument. Two forced zeros in higher-fork trees there reduce their dimension enough to rule out the competing opening. See [FourFork](FourFork.md) and [TopLayers](TopLayers.md).

## What the decimal digits reveal

Let $v$ be the value immediately before the $m=3$ update. Define $i=A(5,v-9)+2$. The fourth row of the Ackermann function satisfies $A(4,n)+3=b_{n+2}$. Applying this to the final update gives

$$
h-4=A(5,v-8)+3=b_i,\qquad
\mathrm{TREE}(3)=4b_{b_i+1}-1.
$$

The [earlier decimal theorem](src/TREEnDigits.lean) identifies $h-4$ as the exact number of matching trailing digits of TREE(3) and TREE(4). [Agreement.threeFour](TreeThree/Agreement.lean) therefore identifies that number as a pure tower of twos. Its index $i$ still depends on $u$.

[Agreement.hundredCommon](TreeThree/Hundred.lean) certifies that the **number of matching digits** ends in the following 100 digits.

    4422568887190225094017989855389270912121282841628624570145528696872600159853338098615075353432948736

The height $h$ ends in the same block with the last four digits changed to 8740. For comparison TREE(3) itself ends in 94460301413731794943. These are three different integers.

## Lower bound

The new construction first uses 253 moves in the two-colour game to reserve a second copy of a one-colour construction. In each copy, successively shorter lists of combs with a three-leaf star at the end increase the available turn. Then the construction plays the affordable fork counts in descending order. The [full arithmetic definitions](Construction.md) give two integers $H,H_2$ that use no maximization over trees. Lean verifies

$$
4b_{H-3}-1 < 4b_{H_2-3}-1 \le \mathrm{TREE}(3).
$$

The strict comparison is with this project's earlier bound. The theorem names are TreeThree.improves and TreeThree.stronger.

## The remaining input

One can specify $u$ by a single smaller game. At turn 2 allow any red and blue tree with a blue vertex, or an all-red tree containing either a three-leaf star or a fork with two arms of length two. If $P$ is its longest legal length, then $u=2+P$. This excludes all red combs. [Front.three](TreeThree/Front.lean) provides a terminating search for $P$ and connects its result to TREE(3). The search is computationally infeasible. Evaluating $P$, or otherwise evaluating $u$, remains the central problem.

The results also hold with the corresponding clocks for any number of colours at least three. See [the research log](PROGRESS.md) and [verification transcript](verification.txt).
