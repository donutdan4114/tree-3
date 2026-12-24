# A stronger TREE(3) lower bound from nested replays

The [next construction](Pure.md) takes this note's full lower bound as its starting point.

**Theorem.** Let $L$ be the [previous projected lower bound](Inversion.md), including the endgame. Let $R_0(x)$ be a tower of $x+1$ twos. For $j=0,1,2,3$, define $R_{j+1}(x)$ by starting at $x$ and performing $R_j$ exactly $x$ times. The new construction gives

$$
\boxed{R_4(L)< C+w(C)\le L_{\rm new}\le \mathrm{TREE}(3)\le U_2.}
$$

Here $w(x)$ is the maximum length of a one-colour game whose first tree may have $x+1$ vertices. The ceiling $U_2$ is [unchanged](Inversion.md). See [HyperFinal.direct, projection and interval](TreeThree/HyperFinal.lean). This comparison uses the previous **full** lower endpoint, including all the earlier phase estimates. It gives no estimate of the fraction of TREE(3) reached.

## What the comparison means

A tower of four twos is $2^{2^{2^2}}=65{,}536$. So $R_0(3)=65{,}536$. Even $R_1(3)$ asks you to build that tower, then build a tower of 65,537 twos, then use the result plus one as the height of a third tower. The next level repeats that entire rule, with each new input setting its own repetition count.

The theorem uses four levels of this repetition rule and starts from $L$ instead of 3. The number four counts the levels in the **comparison**. The legal tree construction uses a different hierarchy whose depth is itself a very large integer.

| Quantity | Lean name |
|---|---|
| $R_0$ | [CombReplay.tower](src/CombReplay.lean) |
| $R_1$ | [CapIter.diagonal](TreeThree/CapIter.lean) |
| $R_2$ | [HyperCycles.second](TreeThree/HyperCycles.lean) |
| $R_3,R_4$ | [HyperFinal.third and fourth](TreeThree/HyperFinal.lean) |
| $L$ | [Bracket.score](TreeThree/Bracket.lean) at [DiagonalNext.uLow](TreeThree/DiagonalNextWindow.lean) |
| $C,L_{\rm new}$ | [HyperBound.count](TreeThree/HyperBound.lean) and [HyperFinal.current](TreeThree/HyperFinal.lean) |

## A legal way to start over

On turn $i$ a tree has at most $i$ vertices. Earlier trees must never embed into later ones. Embeddings can move the root and must preserve colours, distinct vertices and lowest common ancestors. Children are unordered.

A replay replaces each tree of a legal sequence with a block of trees. Inside the block, one branch identifies the original tree and a second branch runs another legal sequence. A comparison between blocks would force the original trees to compare. A comparison within a block would force the side trees to compare. The challenge is that an embedding can move down the tree or exchange branches.

The [box argument](DiagonalNext.md#how-the-tree-markers-work) uses a marker to prevent those exchanges. In the new proof, an outer replay reserves a marker and all inner replays keep it absent. There is also a replacement marker for the next replay. Their shapes depend on the depth.

Let $D_k(t)$ have a green root and $k$ copies of $t$ as children. At depth $d$, write

$$
Q_0(t)=t,\qquad Q_d(t)=D_{d+3}(D_{d+3}(t))\quad(d>0),\qquad
Z_d(t)=D_3(D_1(Q_d(t))).
$$

The original marker is the blue-green-green path $t_0$. The box has the form $G(G(Q_d(t),X),A)$ for green root $G$, source $X$ and side $A$. The side avoids $Q_d(t)$. The source avoids $Z_d(t)$. The [marker proof](TreeThree/HyperTag.lean) checks three facts.

1. An inner replay can preserve the outer exclusion. A forbidden pattern with too many arms for a new root would have to occur inside one child. The source and side already avoid the outer marker. The condition `Allowed` protects the added marker. [Hyper.outer](TreeThree/HyperTag.lean) uses this to protect the outer double branching.
2. [Hyper.store](TreeThree/HyperTag.lean) proves that a completed box still avoids $Z_d(t)$. Its root has only two children. The three-way split required by $Z_d(t)$ cannot occur there. The inner frame, payload and side are checked separately.
3. [Hyper.move](TreeThree/HyperTag.lean) permits $Z_d(t)$ to become the marker for the next replay. This is what lets the number of inner replays vary from one source tree to the next.

## Depth and vertex cost

Write $f^{[m]}(x)$ for $m$ successive applications of $f$ to $x$. Fix $n=$ `SafeBound.base`, which is `HighFan.count` minus seven. [SafeSeed.seed](TreeThree/SafeSeed.lean) supplies $n$ trees at starting allowance eight in the restricted class [Low](SafeBoost.md#the-starting-point), with $n\ge249$ by [SafeBoost.baseSize](TreeThree/SafeBoost.lean). Put $g(m)=w^{[m]}(1)$.

The [numerical operators](TreeThree/HyperMath.lean) act on functions $f$ of one integer. For the first operator, let $b(x)=f^{[x]}(n)$ and set

$$
P_0(f)(m)=b^{[m]}(0).
$$

To define $P_{d+1}(f)$, form a list of functions $f_0=f$, $f_{i+1}=P_d(f_i)$. With $a(x)=f_x(n)$, put

$$
P_{d+1}(f)(m)=a^{[m]}(0).
$$

The [previous construction](DiagonalNext.md) uses $P_2(g)$, as checked by `Hyper.eqSuper`. For functions satisfying the growth and monotonicity assumptions in `Fast`, [Hyper.higher](TreeThree/HyperMath.lean) proves $P_{d+1}(f)(x)\ge(P_d(f))^{[18]}(x)$ for $x\ge20$. A numerical comparison alone does not give a playable sequence.

In [HyperPlay](TreeThree/HyperPlay.lean), an allowance increase of $e$ lets a replay apply $f$ to a guaranteed length. If the marker has at most $3e$ vertices and $e\ge3$, the replacement costs

$$
e'=|Q_d(t)|+10+2e.
$$

The [cost proof](TreeThree/HyperBudget.lean) gives $|Z_d(t)|\le3e'$ and $e'\le 2^n e$ whenever $d\le n$ and $n\ge20$. A fixed factor of 65,536 sufficed through depth 144. To scale further, the argument uses a property needed only for $x\ge n$,

$$
2e(2^n)^x+1\le f(x).
$$

The [seed and propagation lemmas](TreeThree/HyperCost.lean) establish it for $g$ with $e=3$ and show that two applications of a sufficiently large $f$ absorb the increase in $e$. [Hyper.realize and Hyper.global](TreeThree/HyperPlay.lean) combine the growth and embedding arguments by induction. Every level up to and including $n$ is playable.

## The actual lower bound

Use $K=$ [SafeBoost.credit](TreeThree/SafeBoost.lean), the length guaranteed by the [spare-branch opening](SafeBoost.md). Either surviving fourth move permits a fresh restricted game at turn $15+K$. For $1\le d\le n$ define

$$
e_d=3(d+3)^2+(d+3)+17,\qquad r_d=\left\lfloor\frac{7+K}{e_d}\right\rfloor,
\qquad C_d=14+K+P_d(g)^{[r_d]}(n).
$$

The budget fits because $8+e_d r_d\le15+K$. One can append a full one-colour game, giving $C_d+w(C_d)\le\mathrm{TREE}(3)$ by [HyperBound.lowerAt](TreeThree/HyperBound.lean). We use $C=C_n$. The intermediate levels $3$ and $144$ cost 131 and 64,991 respectively. Each clears the preceding direct guarantee including its one-colour ending, and $C$ does the same to level 144. See [HyperBound.comparison](TreeThree/HyperBound.lean). The [97-vertex proposal](DiagonalNext.md#possible-third-diagonal-unproved) uses different markers and remains unproved.

For the projected score put $W=C+1$, $v=\max(\operatorname{ternary}(W),W+w(W-4))$ and

$$
u=\max\bigl(\text{DiagonalNext.uLow},\operatorname{floorAt}(C),\operatorname{binary}(v)\bigr),
\qquad L_{\rm new}=\operatorname{score}(u).
$$

The three phase estimates in [HyperWindow.project](TreeThree/HyperWindow.lean) imply $C+w(C)\le L_{\rm new}\le\mathrm{TREE}(3)$. This still depends on a one-colour maximum. No search for the exact three-colour length has been evaluated.

## Why the four-level comparison holds

Let $B(y)=\operatorname{score}(\operatorname{binary}(\operatorname{ternary}(y)))$ and $p(y)=y+w(y)+10$. For $y\ge10$, [HyperCycles](TreeThree/HyperCycles.lean) gives

$$
y\le B(y)\le y+w(y),\qquad x\le B(y)\Longrightarrow R_2(x)<B(y+6).
$$

The first three additional units make the ternary recurrence reach $B(y)+4$. Three more take it past $16B(y)$. This pays for $x$ jumps of $R_1$ because the binary recurrence needs only four units per jump. [HyperWindow.iterateBound](TreeThree/HyperWindow.lean) verifies that payment.

[HyperFinal.move](TreeThree/HyperFinal.lean) therefore gives $R_3(x)\le B(y+6x)\le B(p(p(y)))$ when $x\le B(y)$. Put $M=C_{144}$. [HyperBridge.single](TreeThree/HyperBridge.lean), [HyperCompare.third](TreeThree/HyperComparison.lean) and [HyperCompare.twice](TreeThree/HyperSpread.lean) imply $2L\le M$. The crucial numerical estimate [HyperCompare.spreadTo](TreeThree/HyperSpread.lean) then gives $4p^{[2L]}(M)\le C$.

Start at $x=L$, $y=M$. Each application of $R_3$ costs two applications of $p$. After $L$ repetitions, $z=p^{[2L]}(M)$ satisfies $0<z<C$. Monotonicity of $w$ finishes the strict comparison,

$$
R_4(L)\le B(z)\le z+w(z)<C+w(C).
$$

The [final proof](TreeThree/HyperFinal.lean) retains the earlier upper endpoint. The winner between the two openings, the exact length, and priority relative to other work remain open.

## Reproduction

For the combined theorem, run `. ./env.sh` and `lake build TreeThree.HyperFinal` after [setting up the repository](README.md#reproduce-the-verification). Run `./verify.sh` for the full audit. The earlier PDFs describe earlier constructions. They do not contain this argument.
