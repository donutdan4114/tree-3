# Reusing the construction at each fan width

Private research note. Write $G$ for `Guard.count` and $w(x)$ for the maximum one-colour length from turn $x+1$. The previous complete lower bound was $P=G+w(G)$. [FanGuard.distance](TreeThree/FanGuard.lean) proves that the new bound exceeds $P\,2^P$ and gives a stronger comparison using the entire previous guard construction at a larger input.

## What a fan buys

[Guard](Guard.md) used unary green branches ending in a single blue leaf. Replace that leaf by a fan of $j$ blue leaves under the last green vertex. Each guard now has a width $j\ge1$ and a height parameter $h\ge0$ counting the green vertices above that parent. It costs $j+1+h$ vertices.

Each full play using widths through $d$ can be lifted by adding $k\ge2$ guards of width $d+1$ to every terminal branching vertex of its lines. Three facts make the lift work.

* A fan cannot embed in a narrower one. A branching vertex requires distinct outgoing branches. A unary green run does not provide them.
* The original body cannot embed in any guard. Its last arm needs a green vertex, while the fan has only blue leaves below its branch point. The earlier bands on a line each have at most one child that can take a guard. Two new guards therefore force an embedding to reach the terminal branching vertex.
* At that vertex the widest source guards must use distinct widest target guards. With equal counts they occupy every such position, and deleting them leaves a comparison of the underlying narrower lines. With unequal counts the source count cannot exceed the target count.

[FanGuardCode](TreeThree/FanGuardCode.lean) proves the reflection and exclusion statements. At fixed width and multiplicity the height differences are independent counters, just as in Guard. Decreasing one difference permits a fresh play of **all the narrower widths**, with their own multiplicities and heights reset.

## Size of the iteration

Write $g^{[r]}(x)$ for $r$ iterations of $g$ starting at $x$. Define

$$
V_0(g,x)=g(x),\qquad
V_{k+1}(g,x)=V_k(g,\cdot)^{[x+1]}(x).
$$

Start $H_0(x)$ with `Guard.wave 0 x`, the descending band sweep at rank $x$. To compute $H_{d+1}(x)$ for $x\ge2$, set $y=x$. For $k=x,x-1,\ldots,2$ in that order, replace $y$ by $V_k(H_d,y)$. Finally return $H_d(y)$. These are the functions wave and power in [FanGuardGrowth](TreeThree/FanGuardGrowth.lean).

For $x\ge20$ and $0\le d\le x$, [FanGuard.paid](TreeThree/FanGuardPower.lean) proves a legal play of at least $2w(H_d(x))$ terms with initial budget

$$
4x^2+d\,x(x^2+x+2)\le 2w(x).
$$

The first summand covers the band sweep. Each level adds at most $x$ guards, with at most $x$ height increments of size at most $x$ per guard. At every reset the updated input pays for this cost again.

## The complete score

Use the same opening as Guard, with $r(x)=x+1+w(x)$, $q=r^{[8]}(0)$ and $L=w(q)$. Its next budget is at least $6+q+L$. The key saving in [FanGuardStart](TreeThree/FanGuardStart.lean) is $L\le w^{[17]}(4)$. For $y\ge4$ and $x\le y$, $r(x)\le w(w(y))$, so two weak iterations suffice for each of eight updates, followed by one last weak iteration. An existing countdown buys all 17 iterations at initial cost 25.

Set $D=\lfloor(q+L-29)/2\rfloor$. The first setup adds two guards of width $D+4$ and height zero, so the total cost is $25+2(D+5)\le6+q+L$. Three more setups, at widths $D+3,D+2,D+1$, replay the previous post-opening construction and two one-colour blocks. The remaining widths through $D$ support $H_D(P)$. Lean proves $D\ge K+15$, where $K=\lfloor(L-6)/2\rfloor$ is the earlier guard count.

With $R=H_D(P)$, the new count is

$$
C=G+2L+2w(G)+2w(P)+2w(R).
$$

For $T(0)=1$ and $T(n+1)=2^{T(n)}$, the verified comparisons include

$$
P\,2^P<T^{[P]}(P)\le H_1(P)\le H_{D-1}(P)
\le V_P(H_{D-1},P)\le R<C<C+w(C)\le\mathrm{TREE}(3).
$$

The separate colour-game inequality is $C+1\le W$. These are comparisons to earlier constructions in this repository. Optimality, an exact evaluation and literature priority remain open.

Run `. ./env.sh` and `LEAN_NUM_THREADS=2 lake build TreeThree.FanGuard`. The printed dependencies for FanGuard.colour, FanGuard.lower, FanGuard.distance and FanGuard.comparison are `propext`, `Classical.choice` and `Quot.sound`.

## Possible extension above the fans

This proposal is unproved. Replace the side arm $10$ in the split opening by $1(0,0)$. It costs one more vertex. At turn eight use split parameters $(1,0)$ with weak input zero. Then use $(0,b)$ for $b=3,2,1$ with inputs $0,2,8$. The turn bounds $8,9,10,15$ follow from $w(0)\ge1$ and $w(2)\ge5$. The final block alone supplies at least $2^8$ turns.

The changed side arm might permit a new branching vertex above a full fan line $X$. Give it a unary guard $1^{h+1}0$ and $X$ as children. A binary fan cannot enter the unary guard, and the body cannot enter it either. Conversely a vertex requiring both a unary guard and a body on separate branches should be absent in the old line family. Decreasing $h$ could then reset the entire width ceiling to the latest budget. A proof would need to check all crossing embeddings and fund the earlier score from the shorter opening.
