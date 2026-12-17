# Turning the length of a bad history into the depth of a new construction

A bad history of length $d$ can supply $d$ successive markers in a recursive construction. Their input sizes only have to satisfy $|X_i|\le n+i$, with indices starting at zero. The new construction starts at a budget of $6(n+6)$ regardless of $d$. Its output can itself supply the markers for another round.

We use the notation of [Construction.md](Construction.md), including $b_0=2$, $b_{i+1}=2^{b_i}$, the Ackermann–Péter function $A$, the list sweep endpoint $C$, and the descending comb endpoint $E_j$. All endpoints are next free turns. Write $P_d(n,t)$ for the length called `MarkerGrowth.L d n t` in Lean, to distinguish it from the earlier list length $L_d(t)$.

## The marker and the product

Write $[T_1,\ldots,T_k]$ for a new root with the given children, and $\bullet$ for a leaf. All vertices have a single colour. Set

$$
F(X)=[X,\bullet,\bullet,\bullet],\qquad
Q_X(A)=[A,F(X)],\qquad
R_X(A,B)=[A,Q_X(B)].
$$

Write $X\preceq Y$ for embedding. If $F(X)\preceq F(Y)$, then $X\preceq Y$. Indeed, matching the roots places $X$ in a branch of $F(Y)$, and every such branch embeds into $Y$. Diving below the target root gives the same conclusion. A marker entering a binary join must dive into one child because its root needs four distinct branches.

Suppose $F(X)$ enters neither $C'$ nor $D'$. Then

$$
Q_X(A)\preceq Q_X(C')\Longrightarrow A\preceq C',\qquad
R_X(A,B)\preceq R_X(C',D')\Longrightarrow A\preceq C'\ \text{and}\ B\preceq D'.
$$

In the first implication, swapping the children or diving into $C'$ would place the marker in $C'$. The whole source is too large to enter $F(X)$. For the second implication, a dive into $Q_X(D')$ is also impossible. Matching its root would put $Q_X(B)$ inside $F(X)$ or $D'$, and diving again would put the whole source inside one of those trees. Thus both binary joins match in the intended order. [Marker.lean](TreeThree/Marker.lean) verifies these facts without any fixed ordering of children.

## The recursion and its cost

For $g$ a positive length function on the working range, put

$$
S_g(0,l)=0,\qquad S_g(c+1,l)=g(l)+S_g(c,l+g(l)-1).
$$

Let $P_0(n,t)=E_0(t)-t$. For $d+1$ markers and $t\ge 2(n+6)$ set

$$
P_{d+1}(n,t)=
\begin{cases}
E_0(t-n-5)-(t-n-5),&t<6(n+6),\\
S_g(g(k),l),&t\ge6(n+6),
\end{cases}
$$

where $k=\lfloor(t-n-6)/2\rfloor$, $l=t-n-6-k$, and $g(s)=P_d(n+1,s)$.

**Attainability.** Given a bad history $\mathcal X$ of $d$ trees controlled from $n$, the length $P_d(n,t)$ is attainable from $t\ge2(n+6)$. Every output tree avoids $F(Y)$ whenever $Y$ enters no member of $\mathcal X$. If $\mathcal X$ starts with $X$, every output tree contains $F(X)$.

For the empty history use the complete comb sweep. With first marker $X$ and insufficient budget for two recursive calls, wrap a comb sweep in $Q_X$. Its extra cost is $|X|+5\le n+5$. In the other case both $k$ and $l$ are at least $2(n+1+6)$. Apply the induction hypothesis to the remaining history, first to get $g(k)$ heads, then for each head $A$ to get a fresh history of tails $B$. Play $R_X(A,B)$. The remaining history avoids $X$ by badness, so the heads and tails avoid $F(X)$ by induction. The product implications above forbid embeddings within blocks by the tails and across blocks by the heads. The same forced dive proves avoidance of every earlier marker $F(Y)$.

The initial cost is at most $n+k+l+6=t$. After a block of length $g(s)$ the next head has one more vertex available, leaving $s+g(s)-1$ for the next tail history. This gives exactly the series above. The proofs are [MarkerProduct.product and fallback](TreeThree/MarkerProduct.lean) and [MarkerLift.construct](TreeThree/MarkerLift.lean).

## A quantitative comparison

Define an arithmetic hierarchy by

$$
G_0(x)=A(\lfloor x/3\rfloor,\lfloor x/3\rfloor),\qquad
G_{d+1}(x)=G_d^{\,x}(x),
$$

where the superscript denotes iteration. [MarkerGrowth.lean](TreeThree/MarkerGrowth.lean) proves both estimates

$$
\begin{aligned}
P_d(n,t)&\ge4t+2 &&(t\ge2(n+6)),\\
P_d(n,t)&\ge G_d(x)+1 &&(t\ge6(n+6),\ 0\le x\le t).
\end{aligned}
$$

For the linear estimate, the one-fork and zero-fork layers alone give $E_0(r)\ge2^r$ for $r\ge4$. For $r\ge6$, $2^r\ge9r+2$. The smaller budget $r=t-n-5$ still satisfies $r\ge6$ and $t\le2r$. In the product case, the linear estimate at $k$ supplies at least two heads. Its application at $l$ and $l+g(l)-1$ makes the first two tail blocks sufficient.

For the hierarchy estimate at depth zero, take $q=\lfloor t/3\rfloor\ge12$. Layer $q-2$ reaches at least $A(q,q)+2q-3$, and the zero-fork layer doubles the budget. Subtracting $t$ still leaves at least $A(q,q)+1$. Monotonicity of $A$ gives the result for $x\le t$.

At the next depth the first tail block raises the budget to $e=l+g(l)-1\ge t+6\ge6(n+1+6)$. This matters because the original $l$ need not meet the stronger hypothesis. There are $c=g(k)-1\ge t$ blocks left. Whenever the budget $s$ covers $y$, the next budget $s+g(s)-1$ covers $G_d(y)$ by induction. Budgets never decrease. After those $c$ blocks we therefore have

$$
G_d^{\,x}(x)\le e+S_g(c,e)-c=l+P_{d+1}(n,t)-1-c\le P_{d+1}(n,t)-1.
$$

## Repeating the construction

Use the protected opening from [Bootstrap.lean](TreeThree/Bootstrap.lean), with $S=1+E_0(C(19,254))>b_{250}+3$ and $W\ge S$. Its monochrome history runs from turn $254$ to next free turn $S-1$. Thus the following initial values and recursion give attainable history lengths $d_i$ at budgets $n_i$:

$$
n_0=254,\qquad d_0=S-255,\qquad
n_{i+1}=6(n_i+6),\qquad d_{i+1}=P_{d_i}(n_i,n_{i+1}).
$$

In particular $d_{i+1}>G_{d_i}(n_{i+1})$. Each round uses the previous history as marker data. Only the last resulting sequence must be played at $W$.

Choose

$$
R=\left\lfloor\frac{b_{249}-12}{3}\right\rfloor,\qquad
M=P_{d_R}(n_R,S).
$$

Indeed $n_i+8\le2^{3i+9}$ by induction, whence $n_{R+1}+8\le b_{250}<S$. This pays for the final application and gives $M>G_{d_R}(S)$. The [MarkerLift](TreeThree/MarkerLift.lean) theorems `history`, `growth`, `funded`, `gainLarge` and `marked` express these claims.

## Consequences for TREE(3)

Let $U_2$ be the previous explicit floor on $u$ from [Construction.md](Construction.md), and put

$$
s=S+M,\quad
U_3=\max\left\{M+U_2,\ C\big(\lfloor(s-4)/13\rfloor,s\big)\right\},\qquad H_3=E_3(U_3).
$$

Since $d_R>0$, each of the $M$ terms contains a four-child marker. These are noncombs, and none can embed into a list of combs ending in the three-leaf star. Thus one may append either construction underlying $U_2$ with its old budget, or start an entire new sweep at $s$. This proves $u\ge U_3>U_2$. Descending to the three-fork layer and applying the endpoint formula gives

$$
\boxed{4b_{E_3(U_2)-3}-1 < 4b_{H_3-3}-1 \le \mathrm{TREE}(3).}
$$

The strict comparison is with the earlier bound from this repository. Optimality of the marked histories remains open.
