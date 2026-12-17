# The exact game on a unary stem and two sorted arms

Use nonnegative coordinates $(a,b,c)$ with $b\le c$, in the coordinatewise order. The sum may be at most $t+i$ on move $i$, counted from zero. A bad sequence has no earlier term below a later one. Define

$$
F(v)=(6+2(v\bmod 2))2^{\lfloor v/2\rfloor}-4,
\qquad \Delta(v)=v(v+1)/2.
$$

The **maximum length** is
$$
\boxed{Y(t)=F^{\,t}(2)-t-1,}
$$
where exponents on functions denote iteration. The first four lengths are $1,6,89,6\cdot 2^{46}-8$. The strategy is descending lexicographic order on $a,b,c$, restarting each inner coordinate at the greatest value currently affordable.

For rooted one-colour trees with a unique binary branching vertex and both arms at least two edges long, let $a$ be the length above the branch and $b,c$ the sorted arm lengths minus two. The size is $5+a+b+c$. An embedding must send branch to branch, inject the two arms, and preserve the stem. This is precisely the order above. Hence at tree budget $u\ge 5$ use $t=u-5$. At $u<5$ there are no moves. The result concerns this restricted game only.

Throughout the proof, the **endpoint** of a sequence of length $L$ with initial budget $t$ is $t+L+1$. This shift by one simplifies the composition laws. We repeatedly partition a sequence into two classes, grant all moves of the first class before the second, and bound the latter at the larger budget. Precisely, after deleting $r$ moves from any controlled sequence the survivors obey the bound starting at $t+r$. Charging the first class by cardinality alone is always legitimate. When its own budget matters we will instead use a bound on the entire portion up to the first move of the other class, or a separate argument controlling interleavings.

## 1. Sorted pairs

For pairs $0\le b\le c$ of cost $b+c$, with $b<k$ and $t+2\ge2k$, the optimal endpoint is
$$
P_k(t)=2^k(t-2k+5)-4.
$$
For $k=0$ the endpoint is $t+1$. For $k>0$ start with row $k-1$, playing every allowed $c$ from $t-(k-1)$ down to $k-1$. Then repeat with $k-1$ rows. In general the endpoint for $p+m$ rows equals
$$
P_{p+m}(t)=P_p\big(p\cdot 2+P_m(t-2p)-1\big)
$$
for $m\ge1$. Indeed, subtracting $p$ from both coordinates of the upper $m$ rows subtracts $2p$ from their budget.

For the upper bound, induct on $k$. A first move $(p,q)$ leaves at most
$$
G-1=\sum_{i=0}^{m-1}(s-i)
$$
further terms of row at least $p$, where $m=k-p$ and $s=t-2p\ge2(m-1)$. Each such row $p+i$ has $p+i\le c<q\le p+s$. Terms cannot repeat. Including the first term,
$$
G=1+ms-\tfrac12m(m-1)\le P_m(s)-s-1.
$$
The right side has slope $2^m-1\ge m$ in $s$. At $s=2m-2$ the inequality reduces to $3\cdot2^m\ge 2m+4+3m(m-1)/2$, immediate by induction from $m=1$. Grant these upper rows first, then bound the lower $p$ rows by induction. The composition law proves the claim.

With no row bound, choose $k=\lfloor t/2\rfloor+1$ for a lower bound, giving endpoint $F(t)$. For the upper bound, a first move $(p,q)$ leaves at most $\Delta(s)$ further points with $b\ge p$, since $p\le b\le c<q\le p+s$, $s=t-2p$. We have
$$
1+\Delta(s)\le F(s)-s-1.
$$
Check $s=0,1$ and induct by two using $F(s+2)=2F(s)+4$. Grant those points first, then apply the bound for $p$ rows. The endpoint is at most $P_p(2p+F(s)-1)=F(t)$. This proves optimality even when higher rows become affordable later.

## 2. A bound for disjoint copies of lines and planes

A line is a single nonnegative coordinate with its usual cost and order. A plane is an unrestricted pair with sum cost and coordinatewise order. Compare within each copy only. With $k$ planes and $l$ lines at budget $t$, an upper bound on the endpoint is
$$
\phi^k((t+1)2^l),\qquad \phi(v)=(v+1)2^{v-1}\quad(v\ge1).
$$

Induct lexicographically on $(k,l)$. If a line is played first, there are at most $t+1$ moves in that line altogether. Remove them, increasing the initial budget to at most $2t+1$. This costs exactly one factor of two. If the first move is $(x,y)$ in a plane, every remaining point $(u,v)$ of that plane has $u<x$ or $v<y$. In the former case take line $u$ with coordinate $v$. Otherwise take line $x+v$ with coordinate $u$. This introduces at most $x+y\le t$ lines and removes one plane. With $w=(t+1)2^l$ we have
$$
(t+2)2^{l+t}\le (w+1)2^{w-1}=\phi(w),
$$
since $w-1\ge l+t$. Monotonicity gives the bound. Empty play is immediate.

## 3. Numerical estimates

All the estimates here involve elementary powers of two.

1. $F$ is increasing, $F(v)\ge 2v+2$ and $F(v)\ge4v$. Check $0,1,2,3$ and induct by steps of two.
2. $F^2(v-1)\ge(v+2)2^v$ for $v\ge1$. For $v=1$ this is $8\ge6$. For $v\ge2$, $F^2(v-1)\ge F(4v-4)=6\cdot 2^{2v-2}-4$, sufficient since $6\cdot 2^{v-2}\ge v+3$.
3. For $m\ge2$ and $s\ge m-1$,
$$
F^m(s-m+1)\ge(s+2)2^{\lceil ms/2\rceil}.
$$
Indeed $v=1+F^{m-2}(s-m+1)\ge 2^{m-2}(s-m+3)-1\ge\lceil ms/2\rceil$. The last inequality holds at $s=m-1$ since $2^{m-1}-1\ge\Delta(m-1)$ and continues by slope $2^{m-2}\ge m/2$. Apply estimate 2, using $v\ge s$.
4. $F^h(2)\ge (h+2)2^{\Delta(h)}$ for all $h$. Check $h=0$ separately, and use estimate 3 with $m=h+1,s=h$ otherwise, since $F(0)=2$.
5. For $s=2x+d$ we have
$$
\phi^x\big((s+2)2^{\Delta(d)}\big)\le F^s(2).
$$
If $x=0$ use estimate 4. For $x\ge1$ put $h=s-x=x+d$. When $h\ge3$, estimate 4 gives $F^h(2)\ge4(s+2)2^{\Delta(d)}$ since $\Delta(h)-\Delta(d)\ge h$, $2^h\ge8$ and $s\le2h$. When $h=2$ this follows from $92\ge4\cdot6\cdot2$. Now apply $F(4v)\ge4\phi(v)$, a consequence of $v+1\le2^v$, successively $x$ times. The exceptional case $h=1,x=1$ has $s=2,d=0$ and $\phi(4)=40\le92$.

## 4. The first move in the bottom layer

Suppose a triple play at budget $s$ begins at $(0,x,y)$. Put $d=s-2x$. Every later term belongs to one of the regions
$$
b<x,\qquad x\le b\le c<y.
$$

With no restriction on $a$, the first region fits in $x$ disjoint planes, one per $b$, by keeping $(a,c)$. The second fits in $\Delta(d)$ lines, one per sorted pair $(b,c)$, by keeping $a$. In both cases cost only decreases and comparisons within each copy reflect. Section 2 applied after the first term, then estimate 5, gives endpoint at most $F^s(2)$.

If $0\le a<m$ with $s\ge m-1$, the desired bound is $F^m(s-m+1)$. For $m=1$ use the unrestricted sorted pair result. Otherwise the second region has at most $m\Delta(d)$ points, and the first fits in $mx$ disjoint lines indexed by $(a,b)$. Grant the finite region first. The endpoint is at most
$$
(s+2+m\Delta(d))2^{mx}
\le(s+2)2^{\lceil ms/2\rceil}
\le F^m(s-m+1).
$$
Indeed $m\Delta(d)\le (s+2)\lceil md/2\rceil$ and $1+r\le 2^r$. The last inequality is estimate 3.

## 5. Splitting at the first zero stem

We now prove the unrestricted formula by strong induction on $t$. Let $T=F^{t-1}(2)$ when $t\ge1$. The lower bound follows from the first $t+1$ stem layers. Play $a=t,t-1,\ldots,0$. Each layer starts at effective pair budget $v=\text{current budget}-a$ and the next starts at $F(v)$. The first has $v=0$. This gives endpoint $F^{t+1}(0)=F^t(2)$.

If the first move has $a=0$, Section 4 suffices. Otherwise $t\ge1$. Take the maximal prefix in which every stem is positive, and let $s$ be the budget immediately afterwards. Subtract one from each stem in the prefix. Induction at $t-1$ gives $s\le T$. If the play has ended, its endpoint $s+1$ suffices. Otherwise write the first zero-stem term as $(0,x,y)$, with $x\le y$ and $x+y\le s$.

Let $D$ be the set of positive-stem triples avoided by the prefix, meaning no prefix term is below them. It is a downset among positive-stem triples. Put $K=T-s$. Any continuation using only $D$ from budget $s$ has length at most $K$, again by induction after subtracting one from the whole positive-stem play. In particular

* all members of $D$ costing at most $s$ can be appended in descending cost order, so their number is at most $K$;
* if $D$ contains any more expensive member, it contains at least $s$ affordable members. Descend one coordinate at a time to $(1,0,0)$, decreasing $b$ before $c$. Thus $K\ge s$.

If every member of $D$ is affordable, delete all remaining positive-stem terms. The zero-stem terms, including the first, now have initial pair budget at most $s+K=T$ and the endpoint is at most $F(T)$. Henceforth suppose $D$ contains an expensive member. These observations are essential for arbitrary interleavings. Bounding the positive-stem subsequence by its standalone length after zero-stem terms have begun would be unjustified.

### 5.1. A prefix with positive minimum short arm

Let $\beta$ be the minimum $b$ in the prefix. Suppose first that $\beta\ge 1$. Subtract $(1,\beta,\beta)$ from the prefix and apply induction. With $z=F^{t-1-2\beta}(2)$ this gives
$$
s\le r:=z+2\beta,\qquad F(T)=F^{2\beta+1}(z).
$$

Choose a prefix term $(A,\beta,C)$, so $A+\beta+C\le s-1$. After $(0,x,y)$, the terms with $b<\beta$ fit in $\beta$ planes. Among the others, $c<C$ gives at most $\Delta(C)$ lines indexed by $(b,c)$; $c\ge C$ forces $a<A$, and $b<y\le s$ by avoidance of the zero-stem term, giving at most $As$ lines indexed by $(a,b)$. Thus $l\le s^2$ lines suffice. Section 2 gives endpoint at most $\phi^\beta((s+2)2^l)$. By $F(4v)\ge4\phi(v)$ it is enough to prove
$$
F^{\beta+1}(z)\ge 4(s+2)2^l.
$$

* When $\beta\ge2$, $r\ge6$ and $F^{\beta+1}(z)\ge F^3(r-4)$ since each iterate adds at least two. We have $F^2(r-4)\ge2r^2+2r$, starting with $92\ge84$ at $r=6$. Increasing $r$ by one at least doubles the left side, since $F(v+1)\ge F(v)+2$. The quadratic grows by less than a factor of two. Consequently $F^3(r-4)\ge4\cdot2^{r^2+r}\ge4(r+2)2^{r^2}$.
* When $\beta=1$ and $t\ge5$, $z\ge92$. Here $F(z)\ge2(z+2)^2+2(z+2)$, directly at $92,93$ and then by steps of two. The same conclusion follows.
* For $\beta=1,t=3$ the first term is necessarily $(1,1,1)$. After the zero-stem term the label $b=0$ uses one plane. For $b\ge1$ there are only zero-stem terms with $b<y$, hence at most $s-1$ lines. A sharper count uses $x+y\le s=4$. The possible choices are $x=0,1,2$. When $x=0$ or $1$, the $b\ge1$ terms are confined to $1\le b\le c<y$, so there are at most $\Delta(3)=6$ of them. Grant these first. When $x=2$, there is only the one line $b=1$. Thus the initial argument of $\phi$ is at most $12$, and $4\cdot 12\le F^2(2)=92$.
* For $\beta=1,t=4$, the first term has $b=1$, $A\le2$, $C\le2$. Thus $l\le2s+3\le23$ and $4\cdot12\cdot2^{23}\le F^2(8)$.

### 5.2. A prefix containing a zero short arm

Choose a prefix term $(A,0,C)$, so $A+C\le s-1$. A member of $D$ must have $a<A$ or $c<C$. For each positive-stem survivor after $(0,x,y)$ with $c\ge s$, use the vertical line $(a,b)$ varying $c$. For each with $a\ge s$, use the horizontal line $(b,c)$ varying $a$. These cases are disjoint. Each such **whole line** belongs to $D$ because the prefix coordinates are all below $s$. The zero-stem term also has coordinates at most $s$, so a vertical line requires $b<x$.

Let $m$ be the maximum of $a,b+1$ over the vertical line indices and $c+1$ over the horizontal ones, or zero for no lines. Then $m\le s-2$, since $a<A$, $b+1\le x\le\lfloor s/2\rfloor$ on vertical lines, $c<C$ on horizontal lines, and $s\ge3$ in the expensive case. The number $l$ of these lines satisfies $l\le m^2+\Delta(m)$.

There are at most $(s-1)\Delta(s)$ positive-stem points left inside the box $1\le a<s,\ c<s$. The zero-stem terms after the first contribute at most $x$ further lines ($b<x$) and $\Delta(s)$ finite points. Granting all finite points first, the endpoint is at most
$$
(s+2+s\Delta(s))2^{x+l}\le s^3\,2^{\lfloor s/2\rfloor+l}
\quad(s\ge3).
$$

For $m\ge1$, the downset property gives a quantitative lower bound on the available positive-stem continuation $K$. If the maximum comes from a vertical index $a=m$, then $D$ contains the lines $(i,0,c)$ for $1\le i\le m$, all $c$. If it comes from a horizontal index $c+1=m$, then $D$ contains $(a,0,i-1)$ for $1\le i\le m$, all $a\ge1$. In both cases play the lines in descending $i$, with cost $i+u$ on nonnegative rank $u$. This yields length $2^m(s-m+2)-s-2$. If the maximum comes from $b+1=m$ then $2m\le s$ and $D$ contains $(1,b,c)$ for every $b<m,c\ge b$. Section 1 gives length $P_m(s-1)-s$. Altogether
$$
K\ge
\begin{cases}
2^m(s-2m+4)-s-4,& 2m\le s,\\
2^m(s-m+2)-s-2,& 2m>s .
\end{cases}
$$
The first bound is no larger than the second when needed.

For $t\ge3$ we have $T\ge92$, and
$$
K\ge 3m^2+m+\lfloor s/2\rfloor+18.
$$
For $m=0,1$, use $K\ge\max(s,92-s)$. For $m=2,3,4$, combine $K\ge92-s$ with $K\ge3s-4,7s-20,15s-68$ respectively. For $m\ge5$, the previous display minus $s/2$ is increasing on each branch. At $s=2m$ and $s=m+2$ it is at least $4\cdot 2^m-3m-4$, which suffices by induction from $m=5$.

Finally $s^3\le2^{\lfloor s/4\rfloor+10}$, checked up through $19$ and then by steps of four using $(s+4)^3\le2s^3$ for $s\ge16$. As $2l\le3m^2+m$, the endpoint bound above is at most $4\cdot2^{\lfloor(s+K)/2\rfloor}\le F(T)$.

For $t=1$ the expensive case is impossible. For $t=2$, $T=8$ and $3\le s\le4$. If the first stem is $1$, then the first term is $(1,0,C)$ with $C\le1$. All positive-stem survivors lie on a single horizontal line. Section 2 gives at most $(s+2+\Delta(s-2x))2^{1+x}\le48$. Otherwise the first term is $(2,0,0)$ and all survivors have stem at most one. For $s=3$, Section 4 with $m=2$ after the prefix gives endpoint at most $F^2(2)=92$. For $s=4$, an additional prefix term $(1,b,c)$ has $b+c\le2$. Its positive-stem survivors consist of at most one line and $\Delta(2)=3$ finite points. Hence the endpoint is at most $(s+5+\Delta(s-2x))2^{1+x}\le72$. This completes the induction.

## 6. Why simple grading is insufficient

The order on the two sorted coordinates prevents a direct application of the ordinary monomial shadow proof. Pad by a slack variable $d$ and consider degree-one points $(a,b,c,d)$ with $b\le c$. The first two in descending lexicographic order, the unit vectors of $a$ and $c$, have six distinct upper covers together. The unit vectors of $a$ and $d$ have only five. Thus these initial segments do not minimize the upper shadow. The proof above uses the separate geometry of the sorted rows and the capacity of the untouched positive-stem game.
