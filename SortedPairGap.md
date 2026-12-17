# Sorted arms with bounded stems and arbitrary interleavings

This paper proof gives a second route to the unrestricted formula in [SortedPair.md](SortedPair.md). It also gives the exact endpoint for every bound on the number of stems, and for a partially available highest stem. The proof uses Sections 1–4 of that note. It allows later returns to any previously entered layer.

The points are $(a,b,c)\in\mathbb N^3$ with $b\le c$, cost $a+b+c$ and coordinatewise comparison. Move $i$, starting at zero, has budget $t+i$. No earlier point can be below a later one. We use the shifted endpoint $t+1+\mathrm{length}$ of SortedPair.md. In the unique-fork tree game the actual first budget is $5+t$, so add four to the shifted endpoint for the next free tree turn.

Write

$$
F(v)=(6+2(v\bmod2))2^{\lfloor v/2\rfloor}-4,\quad
P_k(v)=2^k(v-2k+5)-4,\quad
\Delta(d)=d(d+1)/2 .
$$

The notation $F^p$ means $p$ iterations, including the identity for $p=0$.

**The results.**

1. With $0\le a<p$ and $t\ge p-1$, the exact endpoint is $F^p(t-p+1)$.
2. With those $p$ layers and one additional layer $a=p$ restricted to $b<k$, for $k\ge1$ and $t=p+v$ with $v\ge2k-2$, the exact endpoint is $F^p(P_k(v))$.
3. Without a bound on $a$ the exact endpoint is $F^t(2)$.

These bounds are all attained by descending layers, using the sorted-pair strategies in Section 1 within a layer. Playing one unrestricted top layer at effective pair budget $v$ increases the effective budget for the next lower layer to $F(v)$. For a restricted top the next effective budget is $P_k(v)$. In the full game take layers $a=t,t-1,\ldots,0$ and use $F(0)=2$.

## An auxiliary bound with independent lines and planes

Take the $p$ layers $a<p$. In addition allow $x$ separate copies of the unsorted plane $\mathbb N^2$ and $l$ separate copies of the line $\mathbb N$. Each extra copy has its own coordinatewise comparisons, with no comparison across copies or into the original game. Charge each extra point **$p$ plus its coordinate sum**. For $t\ge p$ put $v=t-p+1\ge1$ and

$$
\phi(z)=(z+1)2^{z-1},\qquad
\psi(z)=
\begin{cases}
80 & 1\le z\le4,\\
\phi(z)& z\ge5.
\end{cases}
$$

We will bound the endpoint of this combined game by

$$
\boxed{F^p\big(\psi^x(v2^l)\big).}\tag{1}
$$

The constant 80 permits a uniform comparison when interchanging the order of the iterations. The function $\psi$ is nondecreasing, dominates $\phi$ on positive inputs, and $\psi(4)\le F^2(2)=92$.

Whenever at most $h$ terms of a play are counted separately, the others obey the larger initial budget $t+h$. This gives an endpoint upper bound for the original play, since the removed terms have already been paid for by the increase in budget. We use this only with a count valid regardless of interleaving.

## Numerical inequalities

From the formula $F(z+2)=2F(z)+4$, and directly at $z=1$, we have $F(2z)\ge2F(z)$ for all $z\ge1$. This persists under any number of iterations.

For $s\ge1$, $0\le2b\le s$, put

$$
A(s,b)=(s+2+\Delta(s-2b))2^b.
$$

Then

$$
2A(s,b)\le F(2s),\qquad 3A(s,b)\le\psi(s),\qquad 3F(s)\le\psi(s).\tag{2}
$$

Indeed $A$ is nondecreasing in $b$. In the step from $b$ to $b+1$, divide the difference by $2^b$ and write $d=s-2b$. The result is $s+4+(d^2-7d)/2\ge s-2\ge0$. The maximum is therefore $(s+2+(s\bmod2))2^{\lfloor s/2\rfloor}$. At $s=1,2,3,4$ these maxima are $4,8,12,24$. As $s$ increases by two, the maximum grows by a factor at most four. The first inequality follows from its bases $1,2$ since $F(2s+4)=4F(2s)+12$. For the second use the four small values and check $s=5,6$ directly, then $\phi(s+2)\ge4\phi(s)$. The third follows by the same check and $F(s+2)\le4F(s)$.

For $z\ge1$ and $1\le y\le\psi(z)/3$ we have $\psi(y)\le F(\psi(z))$. For $y\le4$ this follows from $\psi(z)\ge80$. For $y\ge5$ use

$$
F(3y)= (6+2(y\bmod2))2^{y+\lfloor y/2\rfloor}-4\ \ge\ (y+1)2^{y-1}
$$

by $2^{\lfloor y/2\rfloor}\ge(y+1)/3$, immediate by steps of two. In particular (2) gives

$$
\psi(F(z))\le F(\psi(z)),\qquad
\psi(A(s,b))\le F(\psi(s)).\tag{3}
$$

For $m\ge2$, $s\ge m-1$, $0\le2b\le s$, Section 4 with estimate 3 of SortedPair.md gives

$$
A_m(s,b):=(s+2+m\Delta(s-2b))2^{mb}\le F^m(s-m+1).\tag{4}
$$

Set $A_1=A$. Finally, for $k\ge1$ and $v\ge2k-2$,

$$
P_k(v)\ge2(v+1)+2(k-1).\tag{5}
$$

The slope in $v$ suffices after checking $v=2k-2$, where the assertion is $3\cdot2^k\ge6k$.

## A first move below the top

Suppose the first move is $(q,b,c)$ and we are looking at $m$ layers $q,\ldots,q+m-1$ starting at its stem. Write $s=t-q$ and $d=s-2b$. All later terms in these layers have either short arm below $b$, or both arms in the interval $[b,c)$. The latter region contains at most $m\Delta(d)$ terms in total since $c-b\le d$. Charge this finite region and the first term separately. The former region fits in $mb$ lines of offset $q$, one per stem and short arm, keeping the long arm. We grant independence across lines. In the remaining game on stems below $q$ the effective input before applying the line and plane factors in (1) is at most $s+2+m\Delta(d)$. With these $mb$ lines the input becomes $A_m(s,b)$.

This reduction does not assume the $m$ layers are played consecutively. Any previously given extra lines or planes can stay available, with their offset reduced to $q$ whenever necessary.

## Simultaneous induction

For successive $p=0,1,2,\ldots$ establish in order

* the bounded $p$-layer result,
* the estimate (1) for those $p$ layers and all $x,l$,
* the result with the restricted additional layer $a=p$, by induction on $k$.

The first result for $p=0$ is empty play. The third result at $p$ is thus available when proving the first at $p+1$. Empty sequences satisfy all the bounds by the stated constructions.

### The bounded game with $p+1$ layers

Here $t=p+v$ with $v\ge0$. If the first stem is $q<p$, apply the preceding reduction with $m=p+1-q\ge2$ to all layers at or above $q$. By (1) at $q$ and (4) the endpoint is at most

$$
F^q(A_m(t-q,b))\le F^{p+1}(v).
$$

If the first stem is $p$, let its sorted pair be $(r,c)$ and put $d=v-2r$. In this layer at most $1+\Delta(d)$ terms including the first have short arm at least $r$. Charge them all. What remains fits the restricted top game at $p$ with $r$ rows and effective budget $v'=v+1+\Delta(d)$. When $r=0$ this means the bounded $p$ layers alone and $P_0(v')=v'+1$. The endpoint is bounded by $F^p(P_r(v'))$. Section 1 gives $1+\Delta(d)\le F(d)-d-1$, so

$$
P_r(v')\le P_r(2r+F(d)-1)=F(v).
$$

This proves the first inductive step.

### Extra lines and planes at $p$

Fix $p$ and induct lexicographically on $(x,l)$. When both vanish we have just proved the bound. A first move on a line permits at most $v$ moves on it altogether. Remove them, increasing the effective input from $v$ to at most $2v$ while losing one line. A first move in a plane has coordinate sum at most $v-1$. As in Section 2, partition its remaining points by the first failed coordinate and its value, into at most $v-1$ lines with the same offset $p$. Removing only the first term increases $v$ to $v+1$. The induction applies since $x$ drops, and

$$
(v+1)2^{l+v-1}\le\phi(v2^l)\le\psi(v2^l).
$$

For a first move in an original layer $q<p$, the reduction now has $m=p-q$ and $s=t-q=v+m-1$. Use (1) at $q$. The endpoint is at most

$$
F^q\big(\psi^x(A_m(s,b)2^l)\big).
$$

For $m\ge2$, (4) and doubling give $A_m(s,b)2^l\le F^m(v2^l)$. The first inequality of (3), iterated, gives (1).

For $m=1$ one has $s=v$. If $l\ge1$, use (2) and doubling to get $A(v,b)2^l\le F(v2^l)$, then (3) again. If $l=0$, we have $x\ge1$ since the case without extras was handled first. Apply the second inequality of (3) once and the first $x-1$ times. This gives $\psi^x(A(v,b))\le F(\psi^x(v))$, finishing (1).

### A restricted top layer at $p$

The case $k=0$ simply uses the bounded result at $p$. Suppose $k\ge1$, $t=p+v$ and $v\ge2k-2$. If the first stem is $p$ and the first sorted pair begins at row $r<k$, use the finite count $G$ in Section 1 with $k-r$ upper rows and local budget $v-2r$. It bounds the entire number of terms with stem $p$ and row at least $r$, even after returns from lower stems. Delete them. Induction on $k$ gives endpoint at most $F^p(P_r(v+G))$, which is at most $F^p(P_k(v))$ by the row composition inequality in Section 1.

If the first stem is $q<p$, put $m=p-q$ and $s=v+m$. Treat the $k$ sorted top rows as $k$ independent lines, reducing their offset to $q$. Apply the reduction to layers $q,\ldots,p-1$ and use (1) at $q$. The endpoint is at most

$$
F^q\big(2^k A_m(s,b)\big).
$$

By (5), doubling and the two-step formula for $F$,

$$
F(P_k(v))\ge 2^{k-1}F(2(v+1))\ge2^k F(v+1).
$$

For $m\ge2$, (4) gives $A_m(s,b)\le F^m(v+1)$. Applying $F$ a further $m-1$ times in the last display and using doubling proves $2^k A_m(s,b)\le F^m(P_k(v))$. For $m=1$, apply (2) directly to $s=v+1$, using the first inequality in the display. This completes the simultaneous induction.

## Unrestricted stems

Take the first term $(p,b,c)$, set $s=t-p$ and $d=s-2b$. Every later term at stem at least $p$ has short arm below $b$ or both arms in $[b,c)$. The former fit $b$ planes by retaining the coordinates $(a-p,c')$ at each short arm. The latter fit $\Delta(d)$ lines by retaining $a-p$ at each pair of arms. All extra objects can be charged offset $p$. After the first move (1) bounds the endpoint by

$$
F^p\big(\psi^b((s+2)2^{\Delta(d)})\big).
$$

By Section 3, estimate 5, the inner value is at most $F^s(2)$ with $\phi$ in place of $\psi$. When $b>0$, the starting argument is at least four. It equals four only for $s=2,b=1,d=0$, and there $\psi(4)=80\le92=F^2(2)$. At every larger starting argument all iterates agree with those of $\phi$. Thus the endpoint is at most $F^{p+s}(2)=F^t(2)$, as claimed.

In particular no later return to a larger stem can improve the descending-layer strategy. The restricted game on $0\le a<p$ has exact length $F^p(t-p+1)-t-1$ whenever $t\ge p-1$. If $t<p-1$, the unrestricted optimum already fits since it only uses $a\le t$.

