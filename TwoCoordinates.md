# Every longest one-fork history is encoded by a binary word

**Lean result.** If $N=\mathrm{TREE}(r+3)$ and $N+1=2^z$, the suffix starting at turn $z$ has exactly **$(N+1)/8$ possible shape sequences** for each fixed final colour. Every such suffix has the same sequence of vertex counts. The [count for shorter suffixes](#how-many-shapes-can-a-shorter-ending-have) doubles at explicit thresholds. The [higher-dimensional conjecture](Decomposition.md#2-proposed-classification-of-every-optimal-tuple-play) and the value of TREE(3) remain open.

The proof classifies the equality cases of the length estimate in [OrdinaryQuadrant.exactClock](src/OrdinaryQuadrant.lean). It applies to Friedman's uppercase game with moving roots and unordered branches. It does not establish priority.

## The game and the result

Play pairs of nonnegative integers. The first sum budget is $d$, and each move raises the budget by one. A pair is forbidden if it is at least an earlier pair in both coordinates. Write $T$ for the first unused budget, so a play has length $T-d$.

The largest possible $T$ is $2^{d+2}-3$. Exactly $2^d$ histories attain it. Choose any word of length $d$ in $X,Y$ and play its letter counts $(a,b)$ first. Then read the letters in order, keeping $(a,b)$ as the counts of unread letters. At the current budget $t$ use these rules.

* For $X$, decrease $a$ by one. Play $(a,t-a),(a,t-a-1),\ldots,(a,b)$.
* For $Y$, decrease $b$ by one. Play $(t-b,b),(t-b-1,b),\ldots,(a,b)$.

In each line $t$ denotes the budget at the start of the line. The actual clock advances after every pair. For $d=0$ just play $(0,0)$.

For example, $d=2$ and $XY$ give

$$
(1,1),\quad
(0,3),(0,2),(0,1),\quad
(6,0),(5,0),(4,0),(3,0),(2,0),(1,0),(0,0).
$$

The eleven moves use budgets $2$ through $12$. All four words reach $T=13$ and give the same sequence of sums.

## The finite part of the remaining choices

After any nonempty prefix, write $a,b$ for the respective minima of the coordinates already played, $k=a+b$, and $t$ for the next budget. Count the still unforbidden pairs in $[a,\infty)\times[b,\infty)$, ignoring affordability, and call this count $g$. It is finite. A previous pair with first coordinate $a$ bounds the second coordinate of every such survivor from above. A pair with second coordinate $b$ bounds the first.

Put

$$
\Delta=t+g-k,\qquad P=2^k(\Delta+3).
$$

Here $t>k$ because the first pair had sum at most $d$. This is the potential used in [OrdinaryQuadrant.coverUpper](src/OrdinaryQuadrant.lean) with the clock shifted by one for its unit overhead and the finite region counted exactly.

Immediately after the first move $g=0$, so

$$
P=2^k(d-k+4)\le 4\cdot 2^d,
$$

with equality only for $k=d$. This follows from $2^j\ge j+1$ at $j=d-k$. At every later stopping point $P\ge t+3$, with equality exactly when $k=g=0$, by the same inequality at $j=k$.

## When can a move preserve the potential?

If the move leaves both minima unchanged, it removes at least itself from the finite region. Thus $g$ drops by at least one as $t$ increases by one. The potential remains unchanged exactly when a single survivor disappears.

Otherwise let the sum of the minima fall by $h\ge1$. Use primes for the state after the move. If only the first coordinate falls, the move is $(a-h,y)$ with $y\ge b$. The only newly counted survivors lie in the strip

$$
[a-h,a)\times[b,y).
$$

Its size is $h(y-b)\le h(t-k+h)$. Interchanging coordinates gives the other case. If both minima fall, the move itself equals the new pair of minima, so $g'=0$. In all cases

$$
g'\le g+h(t-k+h),\qquad
\Delta'\le\Delta+1+h+h(\Delta-g+h).
$$

Consequently

$$
\Delta'+3\le 2^h(\Delta+3).
$$

Indeed the difference between the right side and the preceding upper bound for $\Delta'+3$ is

$$
(2^h-1-h)\Delta+hg+3(2^h-1)-(h^2+h+1).
$$

The last two terms together give zero at $h=1$ and a positive number for $h\ge2$. Their successive difference is $3\cdot 2^h-2h-2>0$ for $h\ge1$. Hence $P'\le P$. Equality requires $h=1$, $g=0$ and a full-budget move to attain the strip bound.

## Equality forces the word

These inequalities give $T+3\le 4\cdot2^d$. For equality, the first pair must sum to $d$, the final minima must both vanish, and every move must preserve $P$. Thus the minima fall by single units exactly $d$ times. Their order uniquely recovers the word and fixes the initial pair.

Each drop starts with $g=0$. A drop in the first coordinate creates exactly one finite column below the new move. Every point of that column was previously safe because its first coordinate is below the old minimum. Before another drop or the end, the entire column must disappear. Each move must remove exactly one point, forcing the highest remaining point first and then descending without gaps. A drop in the second coordinate forces the corresponding row. These are precisely the two rules above.

Conversely, each prescribed line is legal because it sets a new minimum in one coordinate and descends in the other. Its first move spends the full budget and the remaining moves clear the finite strip one point at a time. The potential is preserved until $k=g=0$. Thus every word attains equality.

## How Lean checks the equality case

In the code the clock is $w=t+1$, since a pair costs $1+x+y$. Lean works with a finite list covering all remaining plays above the current minima. The length of the list plays the role of $g$. It suffices to bound the unplayed suffix of a particular legal history.

1. [TwoCoord.cutEq](TreeThree/TwoCoordCut.lean) applies the existing upper bound to the suffix after a drop. A drop of two or more units loses strictly. Equality forces a single unit, an empty covering list and a full-budget move.
2. [TwoCoord.drain](TreeThree/TwoCoordDrain.lean) starts with the newly opened line as the covering list. Choosing index $j$ leaves only indices below $j$ on that line. Applying the bound again forces the largest available index, then each of its predecessors.
3. [TwoCoord.classify](TreeThree/TwoCoordWord.lean) reconstructs the word. In the code $X$ is `true` and $Y$ is `false`. [TwoCoord.achieve, unique and count](TreeThree/TwoCoordCount.lean) prove that all words succeed, no histories coincide and the duplicate-free list covers exactly the optima.

An alternative is to count just the pairs of the unplayed suffix above the current minima. A legal list has no repetitions, so the same strip bounds apply. The verified proof uses the covering-list formulation.

## Consequence for the end of TREE

Fix the last colour and write $z$ for the first turn of the one-fork block. By [Phase.last](TreeThree/PhasePaths.lean) every optimum for $r+3$ colours ends with an optimal such block followed by $2^{z-1}$ descending paths, and $N+1=2^z$ for $N=\mathrm{TREE}(r+3)$.

A one-fork comb has $x$ unary vertices above its fork, one leaf branch and a second branch with $y$ unary vertices ending in a leaf. Its size is $3+x+y$. The [one-fork order](src/OneFork.lean) and [comb representation](src/CombLevels.lean) give precisely coordinatewise comparison, so $d=z-3$. The endpoint in tree turns is $T+3=2^{z-1}$. By [Phase.combIff](TreeThree/PhaseComb.lean) and [Phase.assemble](TreeThree/PhaseAll.lean), each choice can follow the same earlier optimal blocks.

[TwoCoord.shapeUnique and blockCount](TreeThree/TwoCoordTree.lean) identify equality of coordinates with mutual embedding for one-fork trees. [TwoCoord.every, common and suffixCount](TreeThree/TwoCoordSuffix.lean) establish that every longest history has a listed ending, and that one earlier prefix permits every listed ending for a prescribed final colour.

This gives **exactly $2^{z-3}=(N+1)/8$ suffixes from turn $z$**, counting trees up to vertex renaming with the final colour fixed. Indeed mutual embeddings of finite trees force equal sizes, so each embedding is a bijection preserving the labels and meet. All have [identical vertex counts from turn $z$ onward](TreeThree/TwoCoordSizes.lean). To see this, the first line starts with $t-k=1$ before its drop. A line has $t-k+2$ moves and sends $t-k$ to $2(t-k)+3$. Thus line $j$ has $2^{j+1}-1$ moves, and the sums descend by one from $t$ to the updated minimum sum $d-j$.

The final line alone has $2^{z-2}-1$ moves along a single coordinate axis. Either axis is possible. Both end with the three-vertex cherry immediately before the paths, also verified in [Phase.lastCherry](TreeThree/LastCherry.lean).

## How many shapes can a shorter ending have?

Let $P=2^{z-1}$ be the number of final paths. Keep all $P$ paths and the $m$ one-fork trees immediately before them. Write $d=z-3$ and define

$$
W_k=P-2^{z-k-1}-k,\qquad 0\le k\le d.
$$

Here $W_k$ counts the moves of the last $k$ complete lines. In particular $W_0=0$ and $W_d+1=P-z$ is the entire one-fork block. For a fixed final colour, [TwoCoord.intervalCount](TreeThree/TwoCoordWindow.lean) gives the following exact counts.

| Number $m$ of one-fork trees retained | Possible endings |
| --- | --- |
| $0$ or $1$ | $1$ |
| $W_{k-1}+2\le m\le W_k+1$ for $1\le k\le d$ | $2^k$ |

The last two points of a line show which coordinate changed. One point alone is just the count vector of the unread word, already determined by the later lines. This explains why each interval reaches one move beyond the last $k$ complete lines. [TwoCoord.endCount and totalWidth](TreeThree/TwoCoordEnd.lean) also give the count at the complete-line boundaries directly.

For instance $W_1=2^{z-2}-1$. The two [possible final lines](TreeThree/TwoCoordSizes.lean) can still be distinguished when only their last two trees remain. Going back one term before the start of the final line adds no new choice. Thus [TwoCoord.twoEndings](TreeThree/TwoCoordWindow.lean) shows that every suffix length from $P+2$ through $3\cdot2^{z-2}$ has exactly two possible shape sequences.

## Verification

Run `lake build TreeThree.TwoCoordWindow` from the repository after sourcing `env.sh`. This imports all nine modules of the argument. The printed axiom checks use only `propext`, `Classical.choice` and `Quot.sound`. The proofs count a symbolic list of histories without evaluating TREE(3) or enumerating an actual play at the full horizon.
