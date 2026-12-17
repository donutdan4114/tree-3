# A direct upper estimate for the comb stage

This estimate holds for every start from 9 onward. It is independent of the layer exchange in [FourFork.md](FourFork.md). The Lean proof is [Comb.interval](TreeThree/Comb.lean), using the general [sharp tuple theorem](TreeThree/Tuples.lean).

Let $u\ge 9$ be the starting turn of a bad sequence of one-colour combs having at least three forks. Let $h$ be the next free turn after a longest such sequence. Let $A$ be the Ackermann–Péter function, with $A(0,n)=n+1$.

$$
h\ \le\ 6+A(u-3,u-7).
$$

**Proof.** Record each comb as a list of unary run lengths $(a_0,\ldots,a_r)$ between its $r$ forks. Its size is $1+2r+\sum a_i$. Its spine contains $r+\sum a_i$ steps. Each step matches a fork, because a unary step may ignore the extra leaf. The first tree has at most $u-4$ steps. Every subsequent term therefore has at most $u-5$ forks. The first itself also has at most $u-5$ forks, since $2r+1\le u$ and $u\ge9$.

Encode the run list as the following vector of dimension $u-4$.

$$
(a_0,\ldots,a_{r-1},a_r+1,0,\ldots,0).
$$

If a vector is coordinatewise below a later one, its last positive entry forces the later comb to have at least as many forks. Match its forks with the first $r$ target forks. All runs fit, including the last one whether the target has exactly $r$ forks or more. The final spine vertex can land anywhere below the matched steps. This is an embedding, contradicting badness.

At index $i$ starting at zero, the coordinate sum is at most $u+i-2r\le u-6+i$. Append the slack as one more coordinate so that the sum is exactly $u-6+i$. Any increase would project to an increase before appending, so the vectors remain a bad sequence. Apply [León Sánchez and Ovchinnikov, Proposition 2.3](https://arxiv.org/pdf/1508.07508#page=3) with dimension $u-3$ and initial sum $u-6$. The length is at most $A(u-3,u-7)-(u-6)$. Adding $u$ proves the estimate. See also the [corrigendum](https://arxiv.org/pdf/1710.07632#page=1).

For the height in [Barstein, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18), the unknown input is $u=W+P(W,N)$ after the colour and noncomb stages. This is an upper bound **in terms of** that input. It does not supply an absolute numerical upper bound on TREE(3).
