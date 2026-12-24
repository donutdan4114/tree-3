# Three compulsory stages and tighter bounds for TREE(3)

[The six-block refinement](Fusion.md#six-compulsory-blocks) splits the first group below into three and the second into two. [The latest interval](Fusion.md#the-combined-interval) improves both endpoints.

**In every longest game, three groups of moves end on trees of 11, 10 and 8 vertices, in that order.** Each next group opens by using every available vertex. We know exactly when the first group begins. We do not yet know when any of them ends.

The same analysis [raises the guaranteed length](#a-longer-play). A separate [upper-bound argument](#a-smaller-ceiling) lowers the ceiling. These comparisons are with [this project's preceding interval](Repeated.md). For a comparison with the lower bound in *Two bounds for TREE(3)* see [the separate proof](Comparison.md). [Prior work](PRIOR_ART.md) discusses overlap.

## The triple game

On turn $844\,424\,930\,131\,972$, after [the exact one-colour block](WeakOpening.md), five vertices form a fixed frame. Three green rooted trees share the remaining allowance $t=844\,424\,930\,131\,967$. A triple fits another if its three components can be matched in some order so that all three embed. The shared allowance rises by one each turn. As usual, no earlier move may fit any later move.

A singleton is a component consisting of a single vertex. Write $w(x)$ for the weak game whose first allowance is $x+1$. Define $a(t)$ to be the maximum number of moves with **no** singleton and $b(t)$ the corresponding maximum with **exactly one** singleton. That singleton counts toward the allowance. These [definitions](TreeThree/TrioNatural.lean) use ordinary unlabelled trees.

Set $a=a(t)$, $b=b(t+a)$ and $z=t+a+b$. For every $t\ge20$, [Trio.stages and Trio.length](TreeThree/TrioLength.lean) give the following decomposition of a longest framed play and its length $Q(t)$.

| Group | Varying components | Length | Last triple, by size | With frame |
| --- | --- | ---: | --- | ---: |
| First | Three trees, each of size at least two | $a$ | $(2,2,2)$ | 11 |
| Second | Two trees of size at least two and one singleton | $b$ | $(2,2,1)$ | 10 |
| Third | One arbitrary tree and two singletons | $w(z-3)$ | $(1,1,1)$ | 8 |

$$
Q(t)=a+b+w(z-3).
$$

The final free component starts with allowance $z-2$ because the two singletons cost two. Hence the argument $z-3$. Each of the three maxima is attained consecutively. The smallest member of each group must be played last in that group. It fits every other member and could be appended if missing. An undersized first move could be preceded by an enlargement.

[Trio.sizes](TreeThree/TrioFinal.lean) gives the result for the original three-colour game. Put $s=844\,424\,930\,131\,972$. The three last turns are $s+a-1$, $s+a+b-1$ and $s+Q(t)-1$. The **next** turns have tree sizes $s+a$, $s+a+b$ and $s+Q(t)$ respectively. These are distinct transitions with other trees in between.

## Why the groups cannot mix

A singleton embeds into every nonempty tree. Once an earlier triple has a singleton it can still fail to embed into a later all-large triple. So the rules alone do not force the order. The proof uses the hypothesis that the play has maximum length.

Suppose the first triple with a singleton is $(\bullet,A,D)$ at total allowance $j\ge25$, including the five frame vertices. Order the two other components by size, $|A|\le|D|$. Any later triple either avoids $A$ everywhere, avoids $D$ everywhere, or has just one component $X$ containing both, while the other two avoid both. Indeed, hits in distinct components would leave room for the singleton.

Write $U$ for adding a unary parent, and $G(M;v)$ for putting the marker $M$ and all members of the list $v$ below a new root. [Trio.chooseRow](TreeThree/TrioChoice.lean) and [Trio.Row.reflect](TreeThree/TrioRow.lean) encode every later triple into a singleton and two trees.

| Situation | Two trees beside the singleton |
| --- | --- |
| All three components $v$ avoid $A$ | $U^2D,\ G(A;v)$ |
| All three components $v$ avoid $D$ | $U^2A,\ G(D;v)$ |
| $X$ contains both, with two remaining components $v$ | $U^3X,\ G(A;v)$ |

An embedding between codes would imply an embedding between the original triples. The proof accounts for swapping the two output trees. For example $U^2M$ cannot enter $G(M;v)$ if every member of $v$ avoids $M$. In the mixed cases, the number of children, the size order of the two markers and cancellation of a common marker rule out spurious matches. [The cost](TreeThree/TrioReplay.lean) is at most $j-1$ extra vertices per move.

If a later triple without singletons exceeds size $j$, [prune it](TreeThree/TrioPrune.lean) to one tree of every size from $j$ down to 11, retaining an edge in each component. These $j-10$ moves are safe after the original prefix because they embed in the later tree. None can enter a code with a singleton. Ten more moves have the form $(\bullet,U^{3+i}A,U^3A)$ for $i=9,\ldots,0$. They cost at most $j+15\le2j-10$ each and cannot enter the codes. The next allowance is now $2j$, enough to replay everything after the first singleton. Replacing one move by this entire lead-in contradicts optimality. See [Trio.patch](TreeThree/TrioPatch.lean).

Thus every later all-large triple was already affordable at the first singleton. The [exchange argument](TreeThree/TrioCut.lean) now forces this cut in every optimum. A second cut starts with $(\bullet,\bullet,X)$. All later components must avoid $X$, so [a single packed tree](TreeThree/TrioSingle.lean) beside two leaves suffices for replay. [Trio.blocks](TreeThree/TrioBlocks.lean) proves the three optimal groups. The two cuts are where the condition $t\ge20$ enters.

## A longer play

In this section $L,U$ mean the endpoints **after** [Repeated.comparison](TreeThree/Repeated.lean). Brackets indicate iteration, so $f^{[0]}(x)=x$. Take $R_0(x)$ to be a tower of $x+1$ twos, $R_{i+1}(x)=R_i^{[x]}(x)$ and $D(x)=x+R_{4+x}(x)$. Set

$$
c_1=R_4(R_2(422212465065968)),\quad
c_2=R_5(R_2(281474976710628)),\quad
c_3=R_4(c_2),\quad c=c_1+c_2+c_3.
$$

[Trio.comparison](TreeThree/TrioInterval.lean) proves

$$
D^{[c]}(L)< L' \le \mathrm{TREE}(3) \le H < U.
$$

The three counts come from three distinct ways of earning extra turns.

1. **Duplicate a whole tree.** In place of two equal paths use $(A_i,A_i,X)$, where the $A_i$ form a longest one-colour play at parameter $422212465065980$. One of the two copies must land in a later copy. This would compare two distinct outer moves. While the copies stay fixed, $X$ can play an entire weak game. [TwinRun](TreeThree/TwinRun.lean) guarantees at least $w^{[w(422212465065980)]}(4)$ moves from the triple construction. [The first comparison](TreeThree/TwinRunArithmetic.lean) extracts $c_1$ applications of $D$.
2. **Restart within each outer move.** Give $A$ a new parent and a leaf sibling to form $T$. For decreasing $d=x,x-1,\ldots,0$ use $(U^{|T|+d}X,U^d T,T)$. The branching point of $T$ cannot be placed on a unary stem. At least one of the two marked components must land on a marked component. With the marker fixed, both long components of an earlier row are too big for either later fixed component. Within a row the common stems cancel. The total cost including the frame is $|X|+5+3|T|+2d$. These are [NestedRunTag](TreeThree/NestedRunTag.lean) and [NestedRunPlay](TreeThree/NestedRunPlay.lean). Write $g(x)=w^{[x]}(x)$ and $m=g^{[w(281474976710640)]}(12)$. The extra row at $d=0$ funds the next seed. All three components remain nonsingletons, so $a(t)\ge m$ at the actual start. [The second comparison](TreeThree/NestedRunArithmetic.lean) supplies $c_2$.
3. **Keep the other two groups.** Put $r=\lfloor m/3\rfloor$ and $e=g(r)$. The second group uses $(\bullet,P_{d+1},U^dX)$ with $P_j$ a path on $j$ vertices and $d$ decreasing from $r$ to one. Neither earlier nontrivial side fits a later fixed path. [The path construction](TreeThree/TrioMiddle.lean) and [budget inequalities](TreeThree/TrioBudget.lean) prove $b(t+a)\ge e\ge c_3$ and $w(z-3)\ge w(e)$. These lengths cover the extra restarts in the two-side game.

With $J$ as in [the previous construction](Repeated.md#exact-lower-bound-rule) and $L_0$ the [PureFinal lower endpoint](TreeThree/PureFinal.lean), the new guarantee is

$$
L'=J^{[e]}\big(J^{[\lfloor m/8\rfloor+1]}(L_0)\big).
$$

The factor eight, spare space and transition from three to two sides are checked in [TwinRun.finish](TreeThree/TwinRunTotal.lean) and [Trio.room](TreeThree/TrioInterval.lean).

## A smaller ceiling

Use $A(x)=S(Q_{\rm bin}(x+6))$ from [the previous upper calculation](Repeated.md#the-upper-calculation), where $S$ is the score and $Q_{\rm bin}$ is the binary-phase function. Define

$$
V(x)=A^{[x]}(x),\qquad B(x)=V^{[\lfloor x/4\rfloor]}(x),\qquad T(x)=A^{[B(x)+x]}(x).
$$

Write $N=\mathrm{TREE}(3)$. The earlier argument adds $k_\ast$ moves to an **auxiliary** game with a known ceiling. The [new replay](TreeThree/SelfPaid.lean) keeps that prefix, encodes the marked part of an optimal play, then uses a remaining flag to run a further one-colour construction. Wide forests use a marked root, while two sides use separate coordinates. Path lengths three, two and one separate the last three runs. [SelfPaidRaise](TreeThree/SelfPaidRaise.lean) proves that the final run can supply $B(N)+11$ moves. This gives $k_\ast+N+B(N)$ paid steps. It does not enlarge a legal play of length $N$.

Removing the first $k_\ast$ iterations gives $T(N)\le U$. Since $T$ is increasing in the weak sense, its bounded inverse gives a ceiling. Round down to the last possible endgame score. [SelfPaid.exactGrid](TreeThree/SelfPaidBound.lean) proves the result $H$ is exactly the largest score satisfying $T(H)\le U$. It also proves the margin

$$
A^{[B(H)]}(H)+6H\le U.
$$

This is optimal for the stated inequality on scores. No proof makes $H$ an attainable length.

## Arithmetic version

From the [earlier arithmetic pair](Repeated.md#an-alternative-with-just-arithmetic) $(L_a,U_a)$, use $D^{[c]}(L_a)$ and the largest score $h$ with $T(h)\le U_a$. [Trio.arithmetic](TreeThree/TrioInterval.lean) and [SelfPaid.arithmetic](TreeThree/SelfPaidBound.lean) prove strict improvement over both earlier arithmetic endpoints. These formulas require no unevaluated weak game maximum.

## What remains

[Trio.formula](TreeThree/TrioLength.lean) substitutes $844424930131962+Q(t)$ for the forest length in [the reduction after turn ten](Ten.md#what-remains-to-evaluate). The two restricted maxima $a(t)$ and $b(t+a)$ remain to be evaluated. Even a solution of those two games would leave the weak game at a very large argument, the two-side game and the subsequent phases. One next test is whether the first component of an optimal all-large triple can be forced to be an edge. The cut proved here alone does not settle that.
