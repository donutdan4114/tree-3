# Three successive lower bounds for TREE(3)

**Each bound strictly exceeds the previous one, including its whole final one-colour game.** Here is a way to read the last two increases without learning the notation. Start with the earlier number of moves. Form a tower of that many twos, then form a tower whose height is the result. Repeat the operation as many times as the earlier number of moves. Even this falls short of the next guarantee.

A small example illustrates the rule. Starting at 3, the first tower is $2^{2^2}=16$. The second tower has 16 twos. The third tower has as many twos as the *value* of the second tower. For the comparison proved here the starting number is already an enormous lower bound on TREE(3).

These are local Lean results. They concern Friedman's game with unordered children, movable roots, matching colours and preservation of pairwise lowest common ancestors. They establish no priority claim, exact value or numerical evaluation. The proof uses the same one-colour maximum as [the earlier proof](Spines.md). For the mathematical context see [Friedman](https://fomarchive.ugent.be/2006-March/010279.html), [Goucher's one-colour definition](https://cp4space.hatsya.com/2012/12/19/fast-growing-2/) and [Deedlit's construction](https://math.stackexchange.com/a/320162).

## Statements

Let $w(x)$ denote the longest one-colour game with at most $x+i$ vertices on its $i$th move, starting at $i=1$. For any function $g$, let $g^{[a]}$ mean composition $a$ times, with $g^{[0]}$ the identity. Put $f(m)=w^{[m]}(7)$ and $N=\lfloor f(6)/6\rfloor$. Lean proves $N\ge w(8)\ge9$.

Write $P_0$ for the [previous spine bound](TreeThree/SpineBound.lean), and let $P_i=C_i+w(C_i)$ for the three counts below. If $T(0)=1$ and $T(n+1)=2^{T(n)}$, the comparisons are

$$
P_0<P_1,\qquad P_1\,2^{P_1}<T^{[P_1]}(P_1)<P_2,
\qquad P_2\,2^{P_2}<T^{[P_2]}(P_2)<C_3<P_3\le\mathrm{TREE}(3).
$$

| Formal statement | What it verifies |
| --- | --- |
| [Segment.comparison](TreeThree/SegmentBound.lean) | The first increase |
| [Band.gap and Band.distance](TreeThree/BandBound.lean) | A comparison by iteration of a high-rank function and the simpler tower comparison |
| [BandTail.distance](TreeThree/BandTail.lean) | The second consecutive tower comparison and the final guarantee |
| [Bracket.bounds](TreeThree/Bracket.lean) | Rounding both sides to the known form of a possible final score |

### 1. Boundaries on a path

Write $L_0(g)=g$ and $L_{k+1}(g)(x)=L_k(g)^{[x]}(x)$. Put $F_0=w$, $F_{r+1}(x)=L_x(F_r)(x)$ and $G_{r,k}=L_k(F_r)$. Begin with $x=N$. For $r=N,N-1,\ldots,0$ replace $x$ by $G_{r,4}(x)$. Call the result $Y$. Then

$$
C_1=7+f(6)+2Y.
$$

An ordinary row is a green vertex with short blue leaves and a continuation. A boundary carries one blue vertex with a green child. The bottom is a green parent with some blue leaves and one green tree. Each boundary lets a new group of rows start at a depth determined by the current budget. An embedding cannot decrease the number of boundaries. At equal counts it cannot decrease the number of ordinary rows preceding the first boundary. See [the comparison argument](TreeThree/SegmentShape.lean) and [the budget proof](TreeThree/SegmentSchedule.lean).

### 2. Arbitrarily many ranks

Now a row can have $a$ long blue arms and $m$ short ones. Each long arm is blue with one green child. The row costs $2a+m+1$ vertices in addition to the continuation. Call $a$ the rank.

Let $U_d$ act on functions of one natural number. Each occurrence of $U_d$ below transforms a **function**. Application to a number comes last.

$$
U_0(g)(x)=g^{[x]}(x),\qquad U_{d+1}(g)(x)=(U_d^{[x]}(g))(x).
$$

Put $R_d(x)=U_d(U_d(w))(x)$. Starting with $x=N$, for $d=N,N-1,\ldots,0$ replace $x$ by $R_d(x)$. Let the result be $Z$. Then

$$
C_2=7+f(6)+2Z.
$$

**Why the rank matters.** At a matched root, the source continuation cannot enter a short or long arm. It must enter the target continuation. Consequently, the long-arm count and the total arm count cannot decrease. The root could also be skipped. [Band.casesBand](TreeThree/BandShape.lean) covers both possibilities. Among rows with ranks at most $d$, every occurrence of rank $d$ needs a distinct occurrence of rank $d$ in the target. With those counts equal, a leading rank-$d$ row forces comparison of the short counters. [Band.topGood](TreeThree/BandStack.lean) proves the property that lets this argument be reused inside another group.

**Why the turns suffice.** [Band.engine](TreeThree/BandRank.lean) gives an overhead of $(2d+2)r$ for $r$ repetitions at rank $d$ above a suitable base family. A preliminary block of length $2w(x)$ supplies the extra space to use $x$ repetitions at the next lower rank. This works because $x^2\le w(x)$ for $x\ge9$ and $d\le x$. At the first step $2N+4N+8$ vertices suffice, available after the six initial two-colour moves and the opening forks. Every later decrease in rank removes the previous highest rank altogether. This permits a restart with the new, larger input.

### 3. Spending the unused turns

Write $M=R_N(N)$ and $I=w^{[M+1]}(C_2)$. Then

$$
C_3=C_2+2M+2I+w^{[I]}(I).
$$

The first and last ranks are distinct. The earlier count used only the last rank's guaranteed length, so the first contributes at least $2M$ additional turns. Every tree of the descending construction contains two rows of some common rank. Such a tree cannot enter a tree with just one row. The extra space therefore pays for a single row whose short counter falls from $M$ to zero. Each setting supports two one-colour histories. Removing the row altogether permits a last countdown on the blue leaves of the bottom tree. All these stages contain blue. Appending a green-only game gives the final $w(C_3)$.

[BandTail.reserved, singles and finish](TreeThree/BandTail.lean) prove these claims. [BandTail.weakTower](TreeThree/BandTail.lean) uses a three-fork comb layer to compare a one-colour game with a tower of twos. The independent [finite test](check_band.py) checks 179,776 ordered pairs of small trees. It supplements the general proofs.

## What remains unknown

The formulas are symbolic. Knowing that one legal construction is longer than another does not rule out much longer constructions. The [joint upper bound and interval](Joint.md) constrain the remaining optimization. We have not proved that either endpoint of that interval is attained.

## Repeating a full descent through the ranks

[AfterBand](TreeThree/AfterBand.lean) improves on the last bound here. Let $P$ denote that **entire** earlier guarantee including its one-colour tail. Recall $w$ is the weak one-colour maximum and $f(6)$ applies $w$ six times to 7. Choose

$$
d=\lfloor(f(6)-5)/2\rfloor,\qquad m=(f(6)-5)\bmod 2.
$$

A sweep $S_d$ applies the existing [rank operations](TreeThree/BandGrowth.lean) in order $d+1,d,\dots,1$ to its input. The input to each operation pays for repetitions at that rank. Define $a=S_d^{[m+1]}(P)$ and $b=S_d(a)$. The [verified new count](TreeThree/AfterBand.lean) is

$$
C=7+f(6)+2w(a)+2w(b),\qquad C+w(C)\le\mathrm{TREE}(3).
$$

With $T(x)$ the tower of $x$ twos, [AfterBand.distance](TreeThree/AfterBand.lean) proves $P\,2^P<T^{[P]}(P)\le b<C$. Even before adding its final monochrome phase, the new construction exceeds the result of applying that tower operation once for every move formerly guaranteed. The warmup costs $2d+m+13$ at turn $8+f(6)$. This maximizes $d$ under that particular cost rule. The theorem [AfterBand.many](TreeThree/AfterBand.lean) gives another choice with more sweeps at a lower rank. We have no proof that these parameters give the best possible guarantee.
