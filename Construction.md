# A lower bound using lists of combs

Use $b_0=2,\ b_{i+1}=2^{b_i}$ and the Ackermann–Péter convention

$$
A(0,n)=n+1,\quad A(m+1,0)=A(m,1),\quad A(m+1,n+1)=A(m,A(m+1,n)).
$$

All clocks below are the next free turn, starting from one. [Barstein, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18) uses three clocks $W,u,h$. At $W$ the play can continue with one colour, at $u$ with combs, and at $h$ with combs having at most two forks. The verified starting estimate is $W\ge b_{250}+3$, and the corresponding endpoint is $\mathrm{TREE}(3)+1=4b_{h-3}$.

## A short bound

Put $B=b_{250}$ and $k=\lfloor(B+5)/3\rfloor$. Then

$$
h\ge A(k,k)+2k-3,\qquad
\mathrm{TREE}(3)\ge 4b_{A(k,k)+2k-6}-1.
$$

A comb with $m$ forks is encoded by the $m+1$ lengths of its unary runs. Comparisons at fixed fork count are coordinatewise, and the vertex count is $2m+1$ plus the sum. Starting with sum budget $n+1$ there is a bad sequence of length $A(m+2,n)-(n+1)$. The construction in [Bound.lean](TreeThree/Bound.lean) raises the first coordinate in a smaller sequence, then uses zero there and recurses on the remaining coordinates. This makes any comparison across the two blocks impossible.

Take $m=k-2$ and $n=k$. The required turn is $3k-2\le B+3$. Since $m\ge3$, every tree belongs to the game that determines $h$. Even starting at the earliest affordable turn, the construction reaches $A(k,k)+2k-3$. In particular, $A(k,k)\ge A(4,k)=b_{k+2}-3$, so this improves the explicit height floor of the cited preprint. Comparison with much larger bounds from other approaches is a separate question.

## Using the earlier noncomb stage

Define the following arithmetic functions. For a function $g$ taking positive integer values, let

$$
S_g(0,t)=0,\qquad S_g(j+1,t)=g(t)+S_g(j,t+g(t)-1).
$$

Set $L_0(t)=1$. To compute $L_{d+1}(t)$, put $x=\lfloor t/6\rfloor$ and use

$$
L_{d+1}(t)=S_{L_d}\big(A(x+5,x+3)-(x+4),\ t-3x\big).
$$

The list construction in [Amplify.lean](TreeThree/Amplify.lean) uses $d$ combs and ends with a three-leaf star. The star alone costs four vertices. Each preceding comb is paired with the entire remaining list under a new binary root. The star makes every code a noncomb. By the list reflection lemma in [CompilerMarkers.lean](src/CompilerMarkers.lean), an embedding must match the combs to a subsequence in order. At equal lengths all positions must match.

From turn $4+12d+t$ a legal list sequence of length $L_d(t)$ exists. The base case uses the star once. In the induction step, choose heads with $x+3$ forks, sum budget $x+4$ and initial cost at most $3x+11$. One more vertex pays for the paired root. This leaves $4+12d+(t-3x)$ for the first tail. For every head, run a complete sequence of tails. When a tail sequence uses $g(s)$ turns, the next head costs at most one more vertex. The new tail budget therefore increases by $g(s)-1$. Within a block the tails prevent embeddings. Across blocks the heads prevent them.

Choose $D=\lfloor(B-1)/13\rfloor$. Then $4+12D+D\le B+3\le W$, giving the purely arithmetic bound

$$
u\ge U=B+3+L_D(D).
$$

## Descending through all fork counts

Set $z=U$. For $m=\lfloor(U-1)/2\rfloor$ down to $3$, replace $z$ by

$$
\begin{cases}
z+1 &\text{if }z=2m+1,\\
2m+1+A(m+2,z-2m-2) &\text{if }z>2m+1 .
\end{cases}
$$

Call the result $H$. A higher-fork comb cannot enter a lower-fork comb. This lets us concatenate all the sequences from the short construction, with a single pure comb in the minimum-budget case. [Layers.lean](TreeThree/Layers.lean) proves attainability and monotonicity. It follows that

$$
\boxed{h\ge H,\qquad \mathrm{TREE}(3)\ge 4b_{H-3}-1.}
$$

The arithmetic definition of $H$ uses no maximum over trees. The proof needs only a construction of legal sequences. It makes no assumption about the proposed optimality argument in [FourFork.md](FourFork.md) and [TopLayers.md](TopLayers.md).
