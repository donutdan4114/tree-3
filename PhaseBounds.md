# How late can the one-colour phases start?

A longer opening buys more vertices for every later turn. This forces a quantitative tradeoff. If the game has to enter its comb phase by a certain turn, it must enter each earlier phase **strictly sooner**, by amounts we can bound without enumerating the opening. The resulting upper bound on the length of the entire game stays the same.

[Phases](Phases.md) proves that every optimum passes through these turns in order. The first tree is a singleton. In the three-colour case, call the remaining colours blue and green, with green the colour of the ending.

| Turn | First tree in this phase |
| --- | --- |
| $W$ | All green, with a vertex having at least three children somewhere in the tree |
| $v$ | Binary and outside the family of combs |
| $u$ | A comb, after which only combs can occur |

A comb is a binary tree in which every branching vertex has at least one leaf child. A path is a comb with no forks. Write $C(t)$ for the first unused turn after playing all affordable comb levels from turn $t$, as given by [Cascade.close](TreeThree/Cascade.lean). This is an arithmetic function, with $C(t)\ge 2t$. For the actual comb start we know $\mathrm{TREE}(3)=C(u)-1$ by the [endgame formula](TreeThree/Bracket.lean). The unsolved problem is to evaluate $u$.

The [later interval](TreeThree/FourInterval.lean) strengthens the lower endpoint strictly and adds a [four-label upper estimate](Fifth.md#consequences-for-the-unsolved-length) after turn 5. The derivation below describes the preceding interval and the arithmetic used in both.

## Two ways to force many turns

Use $L(t)$ for the first unused turn after a longest binary noncomb sequence from $t$, and $H(t)$ for the analogous nonbinary sequence. Thus $v=H(W)$ and $u=L(v)$.

* [LowFork.step](TreeThree/LowFork.lean) takes **any binary tree** $X$ and puts it under a unary parent. That parent and a fixed two-vertex path become the children of a new root. Both arms have at least two vertices, so the result is a binary noncomb. The proof recovers an embedding of the original trees from any embedding of the larger ones, even when the arms exchange places. This costs four vertices. From $s+4$ we can therefore play the encoded binary noncombs from $s$ and then the encoded combs from $L(s)$.
* [Ternary.step](TreeThree/Ternary.lean) takes **any one-colour tree** $X$ and puts it under a root with two additional leaf children. Every arm of the target embeds in its copy of $X$. This handles both exchanges of arms and embeddings that skip the root. The three extra vertices allow a complete one-colour sequence to be played inside the nonbinary phase.

For $s\ge1$ these constructions give

$$
4+C(L(s))\le L(s+4),\qquad 3+C(L(H(s)))\le H(s+3).
$$

The proof needs only the existence of these concatenations at small turns. It does not assume that a separated play from every small turn is optimal.

## Eliminating two game maxima from the inequalities

Start with the trivial lower estimate $t$ for the next unused turn and iterate the inequalities. In [ClockMath](TreeThree/ClockMath.lean), the functions called `binary` and `ternary` are

$$
B(t)=\begin{cases}
t & t\le4,\\
4+C(B(t-4)) & t>4,
\end{cases}
\qquad
A(t)=\begin{cases}
t & t\le3,\\
3+C(B(A(t-3))) & t>3.
\end{cases}
$$

Both are monotone, and [PhaseBounds.forward](TreeThree/PhaseBounds.lean) gives $A(W)\le v$ and $B(v)\le u$. For either function $f$ let $R_f(b)$ be the last integer $x$ such that $f(x)\le b$. The search in [ClockMath.inverse](TreeThree/ClockMath.lean) is arithmetic bisection on $[0,b+1]$. It uses $f(0)=0$ and $f(b+1)>b$.

Let $U$ be the [previous ceiling on the comb start](TreeThree/PayloadBound.lean). Then

$$
W\le R_A(R_B(U)),\qquad v\le R_B(U),\qquad u\le U,
$$

and the three right sides are **strictly increasing**. This replaces using the same coarse cap $U$ for each phase. Establishing that the ceiling for $u$ itself is too large will require additional information. Inverting lower estimates and applying them again need not give upper estimates for the actual phase lengths.

## Combining the results

[PhaseBounds.windows and PhaseBounds.bounds](TreeThree/PhaseBounds.lean) use the [SafeBoost](SafeBoost.md) construction to bound $W$ from below. They propagate this bound forward and keep the stronger of the available estimates at each stage. The projected lower bound on TREE(3) is at least the complete SafeBoost guarantee and at least the previous projected lower bound. No strict comparison between the two projected lower bounds has been proved here. All these estimates are symbolic. The upper expression $\mathrm{score}(U)$ in [Bracket](TreeThree/Bracket.lean) is unchanged.

To check the interval, run `. ./env.sh` and `lake build TreeThree.PhaseBounds` from the repository root.
