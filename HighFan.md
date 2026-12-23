# A new level above the fan widths

Private research note. Let $w(x)$ be the maximum length of a one-colour bad sequence starting at turn $x+1$, and let $P=A+w(A)$ for $A=$ `FanGuard.count`. Write $T(0)=1$, $T(n+1)=2^{T(n)}$, and use $g^{[r]}$ for $r$ applications of a function. The lower bound $C+w(C)$ in [HighFan.distance](TreeThree/HighFan.lean) satisfies

$$
P\,2^P<T^{[P]}(P)\le H_d(P)\le J_0(P)\le J_D(P)<C<C+w(C)\le \mathrm{TREE}(3).
$$

Here $H_d$ denotes [FanGuard.power](FanGuard.md) at its previous depth $d$, and $D=w(8)\ge256$. The new construction starts by increasing the old fan depth to the entire input, $J_0(x)=H_x(x)$. Each further level permits a fresh sequence of such plays after a guard gets shorter. The comparison is against this project's previous bound. Exact evaluation, optimality and literature priority remain open.

## Making room for the new trees

The old split consisted of a green root with a marked body on one branch and a green parent of one blue leaf on the other. This split conflicted with the proposed extension. Every new frame contains some old split, as proved in [HighFan.avoidOld](TreeThree/HighFanFrame.lean). That obstruction also gives a useful separation from every old fan line.

[HighFan.opening](TreeThree/HighFanOpening.lean) makes the split's side branch a green parent of **two** blue leaves. The marked body has $a$ blue vertices each with one green leaf, $b$ blue leaves and one green tree $X$ as children of its own green root. Each split costs $5+2a+b+|X|$. The unchanged six opening trees occupy turns 2 through 7.

| Earliest turn | $(a,b)$ | Input $x$ for a block of $w(x)$ terms |
|---|---|---|
| 8 | $(1,0)$ | 0 |
| 9 | $(0,3)$ | 0 |
| 10 | $(0,2)$ | 2 |
| 15 | $(0,1)$ | 8 |

This leaves a budget of at least $15+D$ for the next tree. The direct estimate required to replay the old fan play is $6+q+L$ from [FanGuard](FanGuard.md). The shorter opening requires some preliminary runs to recover that budget.

## A frame and its order

A frame over $S$ is a green root with the following children.

* $k+1$ copies of a chain of $h+1$ green vertices above one blue leaf
* $b$ additional blue leaves
* $S$, a continuation containing a marked body with $a=0$ and positive $b$ of its own

It adds $(k+1)(h+2)+b+1$ vertices. Down the continuation, successive pairs $(h,k)$ decrease strictly in lexicographic order, ending in a fan line from the earlier construction.

The revised split's marked body and two-leaf fan both need the continuation, since neither fits into a guard or leaf. They would have to occupy distinct branches in a root match. Diving into the continuation leads to the same obstruction, and the old fan line excludes even the original split. Conversely a frame cannot enter an old line, by the single-leaf obstruction above.

For frame-to-frame root matches the continuation must enter the continuation. Guard chains then need distinct guard chains. Thus $h\le h'$, $k\le k'$ and $k+b\le k'+b'$. A dive must enter the continuation. At equal pairs such a dive fails because all further pairs decrease and the old line is excluded. Hence equal pairs force $b\le b'$ and a comparison of the underlying continuations. See [HighFanOrder](TreeThree/HighFanOrder.lean) and [HighFanPlay](TreeThree/HighFanPlay.lean).

## Paying for repeated plays

Define

$$
U_0(g,x)=g(x),\qquad U_{k+1}(g,x)=U_k(g,\cdot)^{[x+2]}(x),
\qquad J_{h+1}(x)=U_x(J_h,x).
$$

At each multiplicity the extra leaf count descends from $x$ to zero. Removing this frame buys one more play, giving $x+2$ repetitions. The next smaller height allows a fresh multiplicity up to the current input.

For $x\ge20$, $h,k\le x$, [HighFan.paid](TreeThree/HighFanPower.lean) supplies at least $2w(U_k(J_h,x))$ terms. Its initial cost is bounded in [HighFan.room](TreeThree/HighFanGrowth.lean) by

$$
4x^2+x^2(x^2+x+2)+(hx+k)(x(x+2)+x+1)\le2w(x).
$$

The first two terms fund the old fan play at depth $x$. Each subsequent call receives a new input and enough turns for the updated cost.

## Recovering the old score

Let $N=$ `FanGuard.length`, so $A=5+q+L+N$. Use [five preliminary frames](TreeThree/HighFanStart.lean) with $k=b=0$ and heights $D+4$ down to $D$.

| Height | Guaranteed length | Source |
|---|---|---|
| $D+4$ | $2w(4)$ | One-colour blocks at initial cost $8+(D+7)=15+D$ |
| $D+3$ | $2L$ | Seventeen iterations of $w$ from 4, using $L\le w^{[17]}(4)$ |
| $D+2$ | $N$ | The complete play after the old fan opening |
| $D+1$ | $2w(A)$ | One-colour blocks |
| $D$ | $2w(P)$ | One-colour blocks |

The final call at height limit $D$ and input $P$ is now affordable. With $R=J_D(P)$, the score is

$$
C=14+D+2w(4)+2L+N+2w(A)+2w(P)+2w(R).
$$

[HighFan.tail](TreeThree/HighFan.lean) provides at least $C-7$ terms starting at turn 8. Each contains blue and avoids every member of `Spine.firstSix`. This statement lets another argument reuse the sequence independently of its original opening. Reinstating those six trees gives `HighFan.colour`, the two-colour inequality $C+1\le W$. The one-colour ending gives `HighFan.lower`.

Run `. ./env.sh` and `LEAN_NUM_THREADS=2 lake build TreeThree.HighFan`. The printed dependencies of `tail`, `colour`, `lower`, `distance` and `comparison` are `propext`, `Classical.choice` and `Quot.sound`.
