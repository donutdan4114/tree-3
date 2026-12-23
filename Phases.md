# The phase boundaries of every longest play

**Lean result.** Every longest game on three or more colours has the same sequence of phase boundaries. In particular the last $(N+1)/2$ trees are paths on $(N+1)/2,(N-1)/2,\ldots,1$ vertices in one fixed colour, where $N$ is the optimum. The preceding move is the three-vertex tree with two leaves. The result fixes neither the value of $N$ nor the shapes within the earlier blocks.

This verifies [Decomposition, section 1](Decomposition.md#1-every-optimum-respects-the-affordable-boundaries) and the final path claim in section 2. It uses Friedman's uppercase game with moving roots, unordered branches, binary meet preservation, and at most $i$ vertices on turn $i$. All clocks below are one-based and each block ends just before the next clock.

## The cuts

For $r+3$ colours let $N=\mathrm{TREE}(r+3)$ and write $W,v,u$ for the endpoints [MultiOrder.W](src/MultiOrder.lean), [BinarySplit.v](TreeThree/BinarySplit.lean) and [TREEn.u](src/TREEn.lean) at $r$. Set $r=0$ for TREE(3). The first singleton eliminates its colour. A single permutation names the final colour among the remaining ones.

| First turn | Terms in this block |
| --- | --- |
| $2$ | Each tree uses a colour other than the final one, possibly alongside the final colour. |
| $W$ | Nonbinary trees in the final colour. |
| $v$ | Binary noncombs in the final colour. |
| $u$ | Combs in the final colour, starting with $f=\lfloor (u-1)/2\rfloor$ forks. |
| $s_m$ | Combs with exactly $m$ forks, successively $m=f,f-1,\ldots,0$. Here $s_f=u$. |

Each block beginning at $W$ or later is nonempty, has the greatest possible length in its own class at its prescribed clock and spends the entire first budget. The colour block also maximizes its own length. For TREE(3), [Phase.three](TreeThree/PhaseAll.lean) gives [Forced.Starts](TreeThree/Forced.lean) for that same colour block. It does not decide between the two candidate fourth moves.

The comb clocks are arithmetic once $u$ is given. For $m>0$ use $s_{m-1}=\mathrm{step}(m,s_m)$ from [Layers](TreeThree/Layers.lean). The next turn after the $m$-fork block, including $m=0$, is

$$
\mathrm{step}(m,s_m)=
\begin{cases}
s_m+1 & s_m=2m+1,\\
A(m+2,s_m-2m-2)+2m+1 & s_m>2m+1,
\end{cases}
$$

where $A$ is the [Ackermann–Péter function](TreeThree/Bound.lean). With $z=s_1$, [Phase.last](TreeThree/PhasePaths.lean) proves $s_0=2^{z-1}$ and $N+1=2^z$, with the path sizes in descending order. The statement gives a literal suffix of the original play by repainting one-colour trees, preserving the vertex numbers.

## Which trees finish the blocks?

There is a short general reason to expect fixed endings. Suppose a class has a least tree $X$, meaning that $X$ embeds into every allowed tree. If no played tree embeds in $X$, we can append $X$ as soon as the budget permits it. In a nonempty optimum the first budget already permits it. Any played tree embedding in $X$ must be last, since it embeds into every possible successor. [LastStar.ofBlock](TreeThree/LastStar.lean) makes this precise, including mutual embeddings and the vertex count.

| Turn in TREE(3) | Required tree, up to labels and numbering | Proof |
| --- | --- | --- |
| $W-1$ | One blue vertex. On the very next turn the first entirely green tree spends all $W$ vertices. | [LastBlue.three](TreeThree/LastBlue.lean) |
| $v-1$ | A green root with three leaves, four vertices in total. | [LastStar.high](TreeThree/LastStar.lean) |
| $u-1$ | A green root with two arms of two vertices each, five in total. | [LastStar.low](TreeThree/LastStar.lean) |
| Last turn of any $m$-fork block | The shortest comb with $m$ forks, of size $2m+1$. | [Phase.lastLayer](TreeThree/LastCherry.lean) |
| $(N-1)/2$ | A green root with two leaves. It is followed by a green path with $(N+1)/2$ vertices. | [Phase.lastCherry](TreeThree/LastCherry.lean) |

These are constraints on every optimal history. They give a concrete example of why sorting by total size cannot explain the full ending. The three-vertex tree is followed immediately by an enormous path, since the path has no branching vertex that could receive the fork.

## Why there can be no interleaving

[Phase.separate](TreeThree/Phase.lean) applies to any alphabet and any permitted class $A$. Let $I$ be downward closed under embedding. Suppose each member of $A\cap I$ embeds into a member of $A\cap I$ with one more vertex, and suppose [Affordable](src/GlobalExchange.lean) holds. This means that in every optimum all later outsiders fit the budget of the first insider. The hypothesis concerns this particular cut in an optimum, even if other legal histories have unaffordable survivors.

Move later outsiders ahead of the first insider, preserving the two internal orders. By the established factorization of the maximum, the retained insiders must achieve the inside maximum at the clock following a longest outsider block. The first tree of an optimal insider block must use its full budget. Otherwise its one-vertex extension can be inserted before it. This extension cannot embed into that tree by size, nor into any subsequent tree by transitivity. Since the first insider originally fit at the earlier clock, no outsider could have moved forward. Consequently the actual outsider prefix and insider suffix were already separately optimal. An empty inside block is possible in the general theorem.

[Phase.boundaries](TreeThree/PhaseMono.lean) first applies this to the comb cut and then to the binary cut within the noncomb prefix. Unary extensions preserve the needed classes. A ternary star, a root with two two-vertex branches, and a leaf witness nonemptiness. For forks the [last three cuts](TreeThree/PhaseCuts.lean) use the two established exchange estimates and the fact that deleting one side leaf of a one-fork comb leaves a path. The [higher cuts](TreeThree/PhaseComb.lean) use [Optimum.postpone](TreeThree/Optimum.lean) recursively on the optimal prefixes, ending with [Fixed.topCollapse](TreeThree/Fixed.lean).

## Checked statements and limits

- [Phase.mono](TreeThree/PhaseMono.lean) works at every unrestricted one-colour starting turn $t\ge 2^{999}$.
- [Phase.combIff and Phase.layerAt](TreeThree/PhaseComb.lean) work for every comb start $t\ge4096$. The former characterizes optimality in both directions as a concatenation of optimal fixed-count blocks. The latter locates any requested count in the actual history.
- [Phase.all and Phase.assemble](TreeThree/PhaseAll.lean) give the decomposition and converse assembly. Independent choices of optimal blocks at these clocks produce a longest history with an arbitrary first colour.
- [Phase.finalLayer and Phase.last](TreeThree/PhasePaths.lean) verify the path countdown and the final two blocks.

The layer theorem leaves the internal optimal histories of each positive fork count unspecified. A [separate proof](TwoCoordinates.md) now counts all one-fork histories. The stronger size-sequence conjecture for earlier layers in [Decomposition](Decomposition.md) remains open. Evaluating TREE(3) still requires determining $u$ or an equivalent missing quantity.

The individual modules build with `lake build TreeThree.LastBlue TreeThree.LastCherry`. The printed axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
