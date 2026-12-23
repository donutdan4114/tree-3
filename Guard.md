# Guarded repetitions for TREE(3)

Private research note. Let $P$ be the complete lower bound from [AfterBand](TreeThree/AfterBand.lean). [Guard.distance](TreeThree/Guard.lean) proves that the new bound exceeds $P\,2^P$. It also gives a much stronger comparison using repeated power towers.

Write $w(x)$ for the maximum length of a legal one-colour sequence with first size budget $x+1$, and $g^{[m]}(x)$ for $m$ iterations of $g$ starting at $x$. Set $f(m)=w^{[m]}(7)$ and $T(0)=1,\ T(n+1)=2^{T(n)}$. Thus $T^{[s]}(s)$ starts with height $s$, builds a tower of twos, then uses that result as the next height, for $s$ towers in all.

## The preceding sweep

The [band operators](TreeThree/BandGrowth.lean) are transformations of functions. They satisfy

$$
O_0(g)(x)=g^{[x]}(x),\qquad
O_{d+1}(g)(x)=(O_d^{[x]}(g))(x).
$$

Let $S_d(x)$ apply $O_{d+1}(w), O_d(w),\ldots,O_1(w)$ in that order. [AfterBand.repeated](TreeThree/AfterBandGrowth.lean) proves $S_d(x)\ge (O_d(w))^{[x]}(x)$ for $x\ge2$. At each rank the construction uses $x+1$ occurrences, with $x$ updated as the ranks fall. The extra occurrence supplies turns for the next rank.

Let $B$ be the complete BandTail bound including its monochrome finish. Take $d=\lfloor(f(6)-5)/2\rfloor$ and $m=(f(6)-5)\bmod 2$. With $H=S_d^{[m+1]}(B)$, set

$$
A=7+f(6)+2w(H)+2w(S_d(H)),\qquad P=A+w(A).
$$

AfterBand.distance proves $B\,2^B<T^{[B]}(B)\le S_d^{[m+2]}(B)<A<P\le\mathrm{TREE}(3)$. The rank $d$ uses the available budget of this particular opening.

## Why the guards work

Add $k\ge2$ distinct branches at the final branching vertex of a line. A branch of height parameter $h$ consists of $h+1$ green vertices followed by a blue leaf. Branches can have equal heights. In a comparison each source guard needs a separate target guard. At an earlier band only one branch could receive a guard, so a matching of the final branching vertex must reach its counterpart. When the guard counts agree, the guards occupy every target guard position. Deleting them leaves an embedding of the original lines.

For equal counts, consider any index $i$ starting at zero. Among the last $k-i$ source guards, at least one must map into the first $i+1$ target guards. This pigeonhole argument requires no ordering of siblings in an embedding. By choosing nondecreasing heights, we may decrease the height at $i$, keep earlier heights fixed, and reset every later difference to a fresh large value. [GuardCompare](TreeThree/GuardCompare.lean) and [GuardWave](TreeThree/GuardWave.lean) formalize this argument.

Define

$$
V_0(x)=S_x(x),\qquad V_{k+1}(x)=V_k^{[x+1]}(x).
$$

For $16\le x$, $2\le k\le x$, and starting budget at least $2w(x)$, Guard.wavePlay supplies at least $2w(V_k(x))$ moves. At each stage $4x^2$ turns of initial budget suffice for the sweep and $k(kx+2)$ more cover the guards. The cubic estimate [Guard.room](TreeThree/GuardSweep.lean) funds both. This is a uniform construction in $k,x$.

## Opening, full score and comparison

Set $r(x)=x+1+w(x)$, $q=r^{[8]}(0)$, $L=w(q)$, $K=\lfloor(L-6)/2\rfloor$, and $s=P+L$. [GuardStart](TreeThree/GuardStart.lean) plays two initial split blocks and then counts the short arms down from nine to one, retaining all earned turns. The next budget reaches $6+q+L$, with $L\ge f(7)$. Four preliminary runs with $K+4$ through $K+1$ guards buy the starting budget $2w(s)$.

Starting at $s$, apply $V_K,V_{K-1},\ldots,V_2$ in that order to obtain $R$. One unguarded sweep follows. [GuardFinish](TreeThree/GuardFinish.lean) gives the score before the monochrome finish as

$$
C=5+q+L+2L+(A-7-f(6))+2w(A)+2w(s)+2w(R)+2w(V_0(R)).
$$

The checked comparisons include

$$
P\,2^P\le s\,2^s<T^{[s]}(s)\le (O_s(w))^{[s]}(s)
\le V_0(s)\le V_K(s)\le R\le V_0(R)< C < C+w(C)\le\mathrm{TREE}(3).
$$

The score drops some earned turns, so the inequalities leave room for improvement. These comparisons concern specific constructions. They establish neither an exact evaluation nor a literature priority claim. The iteration formulas specify the growth being used without assigning an ordinal or a standard hierarchy class.

From the repository root, run `. ./env.sh` followed by `LEAN_NUM_THREADS=2 lake build TreeThree.Guard`. The printed dependencies for Guard.lower, Guard.distance and Guard.comparison are `propext`, `Classical.choice` and `Quot.sound`.

## Next test

A proposed extension ends each green guard in a fan of $\ell\ge1$ blue leaves. The original case has $\ell=1$. If a decrease in width can pay to restart the guard count, a new iteration becomes possible. A proof must show that an earlier ordinary body cannot enter a widened guard, that each comparison still forces both height and width, and that the initial size budget covers all new leaves. The one-leaf proof cannot simply be applied to a multi-leaf arm. This extension has no verified bound.
