# Every longest one-fork history is encoded by a binary word

**Status.** This is a paper argument pending Lean verification. The optimal length is already proved in [OrdinaryQuadrant.exactClock](src/OrdinaryQuadrant.lean). The argument below tracks equality in the strip estimate to classify every optimum in two coordinates. It does not settle the [higher-dimensional conjecture](Decomposition.md#2-proposed-classification-of-every-optimal-tuple-play) or evaluate TREE(3).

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

## A shorter route to a Lean check

One can instead count, with multiplicity, just the pairs of the **unplayed suffix** whose coordinates are at least the current minima. For a legal list they are all distinct. A move that preserves the minima reduces this count by exactly one. A move that lowers one minimum can add at most the cardinality of the same finite strip. A simultaneous drop leaves the count zero. This approach works with finite lists throughout and gives the same numerical inequalities. Equality in a unit strip forces all its points into the suffix. The next drop requires zero remaining points above the current minima, so badness forces the descending line before that drop. This is a proposed formalization strategy.

## Consequence for the end of TREE

Fix the last colour and write $z$ for the first turn of the one-fork block. By [Phase.last](TreeThree/PhasePaths.lean) every optimum for $r+3$ colours ends with an optimal such block followed by $2^{z-1}$ descending paths, and $N+1=2^z$ for $N=\mathrm{TREE}(r+3)$.

A one-fork comb has $x$ unary vertices above its fork, one leaf branch and a second branch with $y$ unary vertices ending in a leaf. Its size is $3+x+y$. The [one-fork order](src/OneFork.lean) and [comb representation](src/CombLevels.lean) give precisely coordinatewise comparison, so $d=z-3$. The endpoint in tree turns is $T+3=2^{z-1}$. By [Phase.combIff](TreeThree/PhaseComb.lean) and [Phase.assemble](TreeThree/PhaseAll.lean), each choice can follow the same earlier optimal blocks.

The paper argument therefore gives **exactly $2^{z-3}=(N+1)/8$ suffixes from turn $z$**, counting trees up to isomorphism with the final colour fixed. All have identical vertex counts at every turn. To see this, the first line starts with $t-k=1$ before its drop. A line has $t-k+2$ moves and sends $t-k$ to $2(t-k)+3$. Thus line $j$ has $2^{j+1}-1$ moves, and the sums descend by one from $t$ to the updated minimum sum $d-j$.

The final line alone has $2^{z-2}-1$ moves along a single coordinate axis. Either axis is possible. Including the paths, the last $3\cdot2^{z-2}-1$ trees have exactly two possible histories. Their common three-vertex cherry immediately before the paths is already separately verified in [Phase.lastCherry](TreeThree/LastCherry.lean).
