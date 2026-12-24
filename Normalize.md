# Why two growth rules change order

One rule makes an extra call at every successor. This advantage disappears at $\omega^2$ for inputs from 11 onwards and returns at the very next successor. Thus an extra call by itself cannot settle which TREE(3) estimate is stronger.

[Lean proof](comparison/Normalize.lean) · [Reproduce the comparison](Comparison.md#reproduction) · [Prior work](PRIOR_ART.md#pointwise-comparisons-below-omega-to-the-omega)

## What Lean verifies

Let $f$ be the structural hierarchy of the [20 December TreeBounds release](https://tree3-bounds.ryansim92.chatgpt.site/review/). Use $P$ for the unshifted weight rules in [Phyrion1343's §2](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/FGH.md#L132-L164). Both start by adding one. At successors $f$ uses $x$ calls and $P$ uses $x+1$ calls, starting at $x$. At limits $P$ chooses the greatest smaller normal form with weight at most the old weight plus $3(x+1)$. We only use this prescription through $\omega^2$.

[Normalize.lean](comparison/Normalize.lean) imports the actual structural function. It implements the weight rules separately in Lean 4.19. The independent project uses Lean 4.33.1. The correspondence with its [source](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Hierarchy.lean) is a mathematical reading. The theorems are unconditional for the explicit model and apply to any ordinal implementation satisfying the displayed local Rules. No equality between the two Lean libraries is asserted.

| Index $a$ | Input | Comparison |
| --- | --- | --- |
| Any finite $a$ | $x\ge0$ | $P_a(x)+1=f_a(x+1)$ |
| $\omega k+m$, finite $k\ge1$ and $m\ge0$ | $x\ge2$ | $f_a(x+1)<P_a(x)<f_a(x+2)$ |
| $\omega^2$ | $2\le x\le10$ | $f_a(x)<P_a(x)$ |
| $\omega^2$ | $x\ge11$ | $f_a(r)<P_a(x)<f_a(r+1)\le f_a(x)$, where $r=\lfloor(3x+10)/4\rfloor$ |
| $\omega^2+m$, finite $m\ge1$ | $x\ge11$ | $2 f_a(x)\le P_a(x)<f_a(x+1)$ |

**How the index changes.** A unit costs 2, an $\omega$ costs 3, and joining two terms costs 1 by the [weight rules](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Norm.lean#L6-L23). Thus a nonzero $\omega k+m$ costs $4k+3m-1$. Zero costs 1. At $\omega(k+1)$ this picks $\omega k+x+2$, two extra successors. At $\omega^2$ the weight is $1+\|2\|=6$, so the new coefficient is $r$ and the finite suffix is zero or one. Structural descent picks $\omega x$. From $x=11$ onwards $r<x$. Even after allowing two extra input units at the lower levels, the smaller coefficient costs an entire row. The proof uses $x+2\le2(r+1)$ and the first iteration in that row at least doubles $r+1$.

**Why the winner changes again.** At the next successor, $P$ gets one extra iteration. Its first call at $x\ge11$ at least doubles $x$. With $y\ge2x$ the new coefficient satisfies $r(y)\ge x+1$. Thus $P_{\omega^2}(y)\ge f_{\omega^2}(x+1)\ge2f_{\omega^2}(x)$. This keeps the factor of two through all remaining iterations. At higher finite successors the same margin persists. The upper comparison follows by starting the structural iteration one input unit higher.

The two full bounds still use far larger ordinal indices. This calculation rules out comparing them by a universal same-input dominance claim based only on the extra successor call. A possible next test is to control actual costs during a chain of consecutive limit descents before the next successor provides fresh calls. The argument must account for inputs and limit norms together.

## Draft extension through all finite powers of omega

This is a paper argument. The checked theorem in [Normalize](comparison/Normalize.lean) stops after the finite successors of $\omega^2$. Write $f$ for TreeBounds.Standard.F and $P$ for the unshifted norm hierarchy. The conventions here come from [Phyrion1343's normal forms](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Normal.lean#L4-L27), [weights](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Norm.lean#L6-L23), [candidate test](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Fund.lean#L86-L116) and [recursion](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Hierarchy.lean#L19-L50). TreeBounds uses the sum and powerSucc cases of Standard.Entry in [the pinned release](https://tree3-bounds.ryansim92.chatgpt.site/review/).

### Claim

Take $x\ge11$. Let $0<\lambda<\omega^\omega$ be a limit, and write $\lambda=\beta+\omega^d$ by removing one copy of the last Cantor term. Here $d\ge1$ is a natural number and $\beta$ has no exponents below $d$.

* For $d=1$ and every finite $m\ge0$, $f_{\lambda+m}(x+1)<P_{\lambda+m}(x)<f_{\lambda+m}(x+2)$.
* For $d\ge2$, set $r=r_d(x)=\lfloor(3x+3d+4)/(3d-2)\rfloor$. Then $f_\lambda(r)<P_\lambda(x)<f_\lambda(r+1)\le f_\lambda(x)$.
* For $d\ge2$ and every finite $m\ge1$, $d f_{\lambda+m}(x)\le P_{\lambda+m}(x)<f_{\lambda+m}(x+1)$.

In particular $\omega^2\cdot2$ has the same coefficient $\lfloor(3x+10)/4\rfloor$ as $\omega^2$. The next power $\omega^3$ uses $\lfloor(3x+13)/7\rfloor$. Each finite successor of these limits reverses the same-input inequality.

### Weight arithmetic

Under the normal form convention, a unit is the unary operator applied to zero and costs 2. The positive integer $j$ costs $3j-1$, hence the unary operator applied to $j$ represents $\omega^j$ at cost $3j$. No longer operator with leading nonzero argument can be this small. Count the joining charge once per term and subtract one at the end of a nonempty sum. Each unit therefore contributes 3 and each $\omega^j$ with $j\ge1$ contributes $3j+1$. An initial segment cancels exactly in the weight inequality.

For $\lambda=\beta+\omega$, the maximal allowed predecessor is $\beta+x+2$. For $d\ge2$, keeping $\beta$ leaves budget $3x+3d+4$. Since Cantor coefficients compare lexicographically, take $r$ copies of $\omega^{d-1}$ first. For the residue $R<3d-2$ take the largest single power affordable, treating a unit as $\omega^0$. This consumes all but at most two units of budget, since the available charges are $3,4,7,10,\ldots,3d-2$. Thus

$$
P_\lambda(x)=P_{A+\delta}(x),\quad A=\beta+\omega^{d-1}r,
\quad\delta\in\{0,1,\omega,\ldots,\omega^{d-2}\}.
$$

For $x\ge11$, $1\le r\le x-1$, the coefficients $r_d(x)$ decrease weakly with $d$, and $x+2<(d-2/3)r$.

### Structural facts

At positive integer input $t$, a successor descent or limit descent weakly lowers $f$ at fixed argument. A limit step here replaces the last $\omega^i$ by $t$ copies of $\omega^{i-1}$. Erasing an appended suffix reaches its retained initial segment, because each step changes only the final term and descents terminate. More generally, at $t\ge2$ an appended $\omega^i$ can be descended to $\omega^j+1$ for $0\le j<i$ by descending one exponent at a time. Remove extra copies until reaching $j+1$, then use two copies of $\omega^j$ and trim the last to a unit. This works also for $j=0$.

Every $f_a$ in this segment is strictly increasing on positive inputs. Induct on $a$. At a successor compare the iterates and then the counts, using extensivity. At a limit and inputs $s<t$, first use induction at index $\beta+\omega^{d-1}s$, then erase extra copies from $\beta+\omega^{d-1}t$ at input $t$.

A useful uniform estimate is $f_{\beta+\omega^d}(t)\ge2^d t$ for $t\ge2$. For $d=1$ retain one successor of $\beta$, which adds at least $t$ through its $t$ calls. For larger $d$, set $C=\beta+\omega^{d-1}$ and descend to $C+1$. Two calls to $f_C$ give at least $2^{2(d-1)}t\ge2^d t$. Also $f_\lambda(t+1)\ge d f_\lambda(t)$ for $d\ge2$. Indeed, after the first limit descent the extra copy at input $t+1$ allows a successor of $C'=\beta+\omega^{d-1}t$. Two calls to $f_{C'}$ already give at least $2^{d-1}f_{C'}(t)\ge d f_\lambda(t)$.

### Induction on the limit

Use transfinite induction on $\lambda$, maintaining the three claims along with $P_\lambda(x)\ge d x$ for $d\ge2$.

For $d=1$, $\beta=0$ is the checked first block. Otherwise $\beta$ is a smaller limit. At index $\beta+x+2$ the previous finite-successor bounds give

$$
f_{\beta+x+2}(x)<P_{\beta+x+2}(x)<f_{\beta+x+2}(x+2).
$$

On the left, two calls to $f_{\beta+x+1}$ already reach $f_{\beta+x+1}(x+1)=f_\lambda(x+1)$. On the right, the displayed upper value is $f_\lambda(x+2)$. These two strict shifted bounds propagate through each successor. For the lower bound use the same $x+1$ calls, preserving a one-unit lead of $P$ after the first. For the upper bound use $x+1$ calls against $x+2$, preserving a two-unit gap by the extra final call. More explicitly, the strict upper inequality alone guarantees a one-unit gap. At the limit base the two-unit gap follows from the previous two-unit bound when $\beta$ ends in exponent one, or by strict growth from the previous upper comparison at input $x+1$ otherwise. The finite base has the same two-unit gap by the finite conjugacy.

Now let $d\ge2$. Lower bounds at $A+\delta$ give $P_{A+\delta}(x)>f_A(r)$ as follows. If its last exponent is $e\ge2$, then $e<d$ and $r_e(x)\ge r$. In the remaining cases use the bounds at exponent one or its successors, or at the immediate successor of a smaller limit. In each case erase the optional suffix and use monotonicity in positive input. Thus $P_\lambda(x)>f_\lambda(r)$.

Set $y=r+1$. The upper bounds below $\lambda$ give $P_{A+\delta}(x)<f_{A+\delta}(x+2)$. Since

$$
f_{A+\delta}(y)\ge f_A(y)\ge 2^{d-1}y>x+2,
$$

two calls suffice to reach that last value from $y$. At input $y\ge2$, $f_\lambda(y)=f_{A+\omega^{d-1}}(y)$ dominates $f_{A+\delta+1}(y)$ by the structural descent above. This proves the squeeze.

To see $P_\lambda(x)\ge d x$ when $r\ge2$, use $f_\lambda(r)\ge 2^d r$ and $2^d\ge d(d-2/3)$ for $d\ge2$ (check 2 and 3, then use $2^d\ge d^2$ for $d\ge4$). When $r=1$, necessarily $d\ge x+3$ and $R=3x+6$, so $\delta=\omega^{x+1}$ and $r_{x+1}(x)=2$. Induction now gives $P_{A+\delta}(x)>f_{A+\delta}(2)\ge f_A(2)\ge2^d\ge d x$.

Finally if $z\ge d t$ and $t\ge11$ then $r_d(z)\ge t+1$. Hence

$$
P_\lambda(z)>f_\lambda(r_d(z))\ge f_\lambda(t+1)\ge d f_\lambda(t).
$$

The first $P_\lambda$ call establishes the factor $d$. The remaining $x$ calls preserve it against $x$ structural calls. For each subsequent finite successor the preceding factor bound and monotonicity of $f$ imply the same comparison at each call. The upper comparison follows by starting $f$ one higher so that the two iteration counts agree, with the strict inequality preserved throughout. This closes the induction.

The argument stops at finite exponents. At $\omega^\omega$ the structural exponent itself depends on the argument. The preceding calculation does not compare either full TREE(3) interval.
