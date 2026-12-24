# A smaller upper bound for TREE(3)

The [repeated inversion proof](Repeated.md) strictly improves the ceiling derived here. The estimate below is the reference point for that comparison.

**This ceiling is below the previous one by at least $\lfloor M/8\rfloor$ iterations of a repeated power-tower calculation.** Here $M$ is an explicit integer defined below. In particular $M\ge\mathrm{TREE}(3)+6$. The proof measures how much we reduced our upper estimate. It leaves the distance to TREE(3) unknown.

## The comparison

Let $T(x)$ be a tower of $x+1$ twos. Set $D(x)=T^{[x]}(x)$, where brackets count successive applications, each starting with the previous output. Let $U_2$ be the [preceding upper bound](Inversion.md), which had already saved $K=T(65537)$ such iterations relative to its predecessor.

The ingredients of the new estimate are arithmetic functions.

* $C$ is [FourLabels.limit](TreeThree/FourInterval.lean), the minimum of four upper estimates.
* $S$ is the [endgame score](TreeThree/Bracket.lean). Its inverse $J(b)$ returns the largest input with $S(x)\le b$ in the range used. The exact game length is known to be in the image of $S$.
* $Q$ is the [binary-phase function](TreeThree/ClockMath.lean). Its inverse $Q^{-1}(b)$ is the largest $x$ with $Q(x)\le b$. Both inverses use bounded integer bisection.

Put $M=Q^{-1}(J(C))$, called `FourLabels.middle` in Lean. The previous use of $M$ bounded the start of the binary phase. It now bounds **the entire game** with room to spare. Round down to a possible score and set $U_3=S(J(M-6))$.

$$
\boxed{\mathrm{TREE}(3)\le U_3\le M-6,\qquad D^{[\lfloor M/8\rfloor]}(U_3)<U_2.}
$$

[UpperGhost.rounding and roundedJump](TreeThree/UpperGhost.lean) give both halves. [Twin.interval](TreeThree/TwinInterval.lean) includes the [lower comparison at that step](Pure.md). The upper calculation does not assume the opening tie theorem. It uses a separate argument about the first seven moves.

## Finding room for one more move

The older upper estimate encodes trees as expressions in a larger ordered set. If an earlier expression embeds in a later one, the corresponding trees embed in that order. Consequently the maximum length of a legal expression sequence is an upper bound. Some expressions never arise from game trees. One of them can safely precede the entire encoded continuation.

Take the row with a fork on turn four. Its unused path $z$ becomes a single labelled terminal $c$ under the [encoding](TreeThree/UpperGhostRoom.lean). The sixth tree becomes $G(G(c))$ and the seventh becomes $G(c,b,b)$, where $G$ is a green node and $b$ encodes the blue leaf.

Consider a surviving green root. A child that contains $c$ must be a terminal. If the child were green, the child would contain $G(c)$ and the full tree would contain the forbidden sixth tree. Thus the green singleton cannot embed into any child that receives $c$. This statement concerns the encoded trees. The original path $z$ does contain green vertices.

The estimate for avoiding the seventh tree separates forests that miss $c$ from those that match it. In the second case it records a child that receives $c$ in a separate coordinate. That coordinate admits an extra expression representing the green singleton. Choose it with an empty remaining forest in the appropriate branch. It cannot enter any later genuine match by the preceding argument. The other branch is disjoint. [UpperGhost.noGreenHit, forestNow and early](TreeThree/UpperGhostRaw.lean) check the order, the cost and all branches of this construction.

The inserted expression occupies turn eight **in the estimate**. We can therefore represent any continuation after just the first seven exclusions, with first allowance nine. Actual play on turn eight would impose a further exclusion. The distinction matters for the following comparison.

## Turning the extra allowance into a smaller ceiling

Let $N=\mathrm{TREE}(3)$ and $R(9)$ be the unrestricted maximum with those seven exclusions and first allowance nine. [ShiftBounds.score9](TreeThree/ShiftBounds.lean) was proved earlier by translating between the two rows with one extra vertex. The new [room calculation](TreeThree/UpperGhostRoom.lean) applies to all four upper estimates. Together they give

$$
S(Q(N+6))+1\ \le\ 9+R(9)\ \le\ C+1.
$$

The added ones cancel. Invert first $S$ and then $Q$ to obtain $N+6\le M$. Since $N$ is itself a score, rounding the resulting bound $M-6$ down to $U_3$ is safe.

For the quantitative comparison, let $a=\max(10,Q^{-1}(M)+1)$. Then $M<Q(a)$. The [arithmetic proof](TreeThree/UpperGhost.lean) shows that for any $x<Q(a)$ and $a+4n+4K\le M$, the result $D^{[n]}(x)$ stays below $U_2$. Each group of four extra input units accounts for one additional application. The proof reserves $4K$ units for the inversions already used in $U_2$.

The stronger count is $n=\lfloor(M-4K-a)/4\rfloor$. The verified inequalities $a\le M/4$ and $16K+30\le M$ imply $n\ge\lfloor M/8\rfloor$. This is a comparison of formal expressions within the project. It establishes neither a record against the literature nor an exact evaluation.
