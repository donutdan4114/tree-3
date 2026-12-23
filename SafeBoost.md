# More replays from a single spare branch

[SafeBound](Safe.md) could repeat its main construction $452{,}101{,}820$ times. [SafeBoost.steps](TreeThree/SafeBoost.lean) proves that the new opening allows **at least $2^P$ repetitions**, where $P$ is the complete [HighFan](HighFan.md) lower bound, including its one-colour ending. [SafeBoost.growth](TreeThree/SafeBoost.lean) makes a separate comparison with the later SafeBound result. **The new replay sequence alone is longer than the entire SafeBound guarantee**, including SafeBound's one-colour ending.

The opening leaves one branch free for a separate game. Each move played inside that branch earns a turn in the full game. After that stage the rules permit much larger trees, giving the main construction room to run many more times.

Lean has verified the statements in [SafeBoost](TreeThree/SafeBoost.lean). See the [repository audit](verification.txt). These are lower bounds for Friedman's uppercase $\mathrm{TREE}(3)$. Exact evaluation and priority relative to other work remain open.

## The starting point

On turn $t$ a tree can have at most $t$ vertices. An earlier tree must never embed into a later one. Write $X\preceq Y$ when $X$ embeds into $Y$. Embeddings are injective and preserve colours and lowest common ancestors. The root can move down, and children are unordered.

Use blue $0$, green $1$, and $G$ for a green root with the indicated children. Start with one red vertex, then $00$, then $0(1,1)$. For move 4 choose either the fork $F=01(1,1)$ or the chain $L=0111$. The argument works after **either** choice. It does not decide which is better.

Three families of trees will be used below.

* [Safe](TreeThree/DGoal.lean) trees contain blue and avoid the four patterns $00$, $0(1,1)$, $F$ and $L$.
* [Low](TreeThree/SafeLow.lean) trees are Safe and also avoid the tag $\tau=011$.
* [Open](TreeThree/T5Wide.lean) allows Safe trees and all entirely green trees.

Write $w(x)$ for the maximum one-colour length starting at turn $x+1$, and $f^{[m]}$ for $m$ applications of $f$. Take $H$ to be `HighFan.count`, and put $P=H+w(H)$ and $n=H-7$. [SafeSeed.seed](TreeThree/SafeSeed.lean) supplies at least $n$ Low terms from turn 8. This sequence is the starting point for two replay rules explained in [Safe](Safe.md).

$$
g(m)=w^{[m]}(1),\qquad
p_n(x)=g^{[x]}(n),\qquad
j_n(m)=p_n^{[m]}(0),\qquad
V(k)=j_n^{[k]}(n).
$$

| Family | Extra allowance | What replaces each source term | Length guaranteed from $m$ terms |
|---|---:|---|---:|
| Low | 3 | A sequence of one-colour trees beside the source term | $g(m)$ for $m>0$ |
| Safe | 19 | A Low sequence beside a marked copy of the source term | $j_n(m)$ |

In one Safe replay, each source move runs its own Low block. The longer a block lasts, the larger the next block can start. A replay returns a legal sequence in the same family, so the rule can be applied again. Thus [SafeGrowth.ramp](TreeThree/SafeRamp.lean) and [SafeBound.play](TreeThree/SafeBound.lean) give two useful estimates.

* From turn $t\ge8$, at least $B(t)=g^{[\lfloor(t-8)/3\rfloor]}(n)$ Low terms are available.
* From turn $8+19k$ or later, at least $V(k)$ Safe terms are available.

The earlier [SafeBound](TreeThree/SafeBound.lean) used $r=452{,}101{,}820$ and $C_0=8{,}589{,}934{,}593+V(r)$. Its full guarantee was $C_0+w(C_0)$. The new proof keeps $V$ unchanged and increases the number of applications of $j_n$.

## Leaving a branch free on turn 15

Let $z$ be the fourth pattern **not played**. If move 4 was $F$, take $z=L$. If it was $L$, take $z=F$. The next ten trees all contain $z$ and avoid the fourth move actually played.

1. On turn 5 enlarge $z$ to five vertices. Extend the chain by one green vertex, or give the fork's green parent a third green leaf.
2. On turn 6 play $G(G(z))$.
3. On turns 7 through 14 play a green root with child $z$ and three kinds of side branches. Use $k$ green two-vertex paths, $u$ blue leaves and $v$ green leaves. The successive triples $(k,u,v)$ are

$$
\begin{gathered}
(0,2,0),\ (1,1,0),\ (0,1,3),\ (0,1,2),\\
(0,1,1),\ (3,0,0),\ (2,0,3),\ (2,0,2).
\end{gathered}
$$

Each row costs $5+2k+u+v$. The four-vertex child $z$ must occupy its counterpart. Each two-vertex path then needs another two-vertex path, each blue leaf needs another blue leaf, and all must go to distinct branches. Consequently an embedding between rows requires $k$, $u$ and $k+u+v$ all to be nondecreasing. [T5WideFront](TreeThree/T5WideFront.lean) checks the sizes and every required exclusion.

The key detail is that every row has **at least two** side branches. From turn 15 use just **one**, playing $G(z,X)$ for any Open term $X$. It costs $5+|X|$, so $X$ can start its own game at turn 10. No row can match the two-child root. A whole row also cannot enter either child, since it is larger than $z$ and contains $z$, which $X$ avoids. The turn-5 tree is blue-rooted, and the turn-6 tree would need another green ancestor of $z$ inside one child. Both are excluded for the same size and avoidance reasons.

In a comparison $G(z,X)\preceq G(z,Y)$ the tag must match the tag, forcing $X\preceq Y$. After this stage, every Safe tree avoids $z$, ruling out an embedding from any earlier tree played since turn 5. Thus [T5Wide.wide](TreeThree/T5Wide.lean) lets us use **any guaranteed length $K$ of the Open game from turn 10**, then begin a fresh Safe game at turn $15+K$.

## Building the game inside the branch

All turns in this section refer to the side branch. [SafeLead.triple](TreeThree/SafeLead.lean) makes room for three Low sequences in one Safe sequence. First play six paths starting at turn 10. They consist of $\tau$ with $7,6,5,4,3,2$ green ancestors in order. Their sizes decrease from 10 to 5. Then use the following blocks, with $a=n$, $b=B(12+a)$ and $c=B(16+a+b)$.

| Earliest turn | Tree for a Low term $X$ | Added vertices | Starting allowance for $X$ | Guaranteed terms |
|---:|---|---:|---:|---:|
| $16$ | $G(\tau,\tau,X)$ | 7 | $9$ | $a$ |
| $16+a$ | $G(\tau,X)$ | 4 | $12+a$ | $b$ |
| $16+a+b$ | $X$ | 0 | $16+a+b$ | $c$ |

Each initial path needs at least two green ancestors of $\tau$, while a tagged block supplies only one and $X$ avoids $\tau$. The two-tag root has too many children to match a one-tag root. Diving into a single tag fails by size, and diving into $X$ fails because it avoids $\tau$. At equal tag counts [SafeMark.cancel](TreeThree/SafeMark.lean) recovers a comparison of the underlying Low terms. Finally, the untagged block excludes all previous terms by absence of $\tau$.

This gives at least $E=6+a+b+c$ Safe terms. Every one contains blue, so an entirely green sequence can follow from turn $10+E$. By [SafeCredit.extend](TreeThree/SafeCredit.lean) the total Open length is at least

$$
K=E+w(E+9).
$$

The offset is 9 because $w(x)$ starts at $x+1$. These green trees occur **inside** $G(z,X)$, whose other branch still contains blue. That is why this use of a one-colour game leaves another one available at the very end.

## The new bound

By [SafeBoost.loaded and both](TreeThree/SafeBoost.lean), the Safe continuation can start at turn $15+K$. The largest integer $D$ satisfying $8+19D\le15+K$ is

$$
D=\left\lfloor\frac{7+K}{19}\right\rfloor.
$$

Count the first four moves, ten preliminary moves, at least $K$ wrapped moves and then $V(D)$ Safe moves. This gives

$$
C=14+K+V(D),\qquad C+w(C)\le\mathrm{TREE}(3).
$$

Every term after the initial red vertex has contained blue. [SafeBoost.colour](TreeThree/SafeBoost.lean) gives $C+1\le W$, where $W$ is the latest starting turn available for the green-only ending in [FundingTail](src/FundingTail.lean). Appending that ending proves `SafeBoost.lower`. All expressions involving $w$ are symbolic. The helper `hold` keeps the iteration count symbolic during Lean checking. [SafeBound.held](TreeThree/SafeBound.lean) proves that it leaves the count unchanged.

## What the two comparisons prove

[SafeBoost.steps](TreeThree/SafeBoost.lean) concerns the **number of replays**. From $n\ge249$ in `SafeBoost.baseSize`, the second Low block can afford at least nine applications of $g$. Thus $b\ge g^{[9]}(n)>P$ by [SafeBound.compareFirst](TreeThree/SafeBound.lean). Therefore $E+9\ge P+5$. [Spine.weakExp](TreeThree/SpineGap.lean) now yields

$$
19\cdot2^P\le 2^{P+5}\le2^{E+9}\le w(E+9)\le K,
\qquad D\ge2^P.
$$

Here $P$ refers specifically to HighFan. Since `SafeBoost.priorSize` gives $P\ge8{,}589{,}934{,}594$, we have $D>r$.

[SafeBoost.growth](TreeThree/SafeBoost.lean) compares **complete bounds**. Put $x=V(r)$, so $C_0=8{,}589{,}934{,}593+x$. The earlier comparison gives $x>P\ge8{,}589{,}934{,}594$. Even one more jump suffices.

* $g(x)\ge3x+1\ge C_0$.
* $g(g(x))\ge w(C_0)$ by monotonicity and [SafeGrowth.gainWeak](TreeThree/SafeCompare.lean).
* $g^{[3]}(x)\ge3w(C_0)+1>C_0+w(C_0)$, using [SafeGrowth.funds](TreeThree/SafeRamp.lean) and $w(C_0)>C_0$.

[One jump](TreeThree/SafeCompare.lean) dominates at least 18 applications of $g$, so $g^{[3]}(x)\le j_n(x)=V(r+1)\le V(D)$. The verified chain is

$$
\boxed{C_0+w(C_0)<V(D)<C<C+w(C)\le\mathrm{TREE}(3).}
$$

This shows how much the guarantee has improved within this project. It gives no estimate of how close $C+w(C)$ is to the true maximum.

## Reproduction

Run `. ./env.sh` and `LEAN_NUM_THREADS=2 lake build TreeThree.SafeBoost` from the project root. The printed dependencies of `loaded`, `both`, `steps`, `colour`, `lower`, `growth` and `comparison` are `propext`, `Classical.choice` and `Quot.sound`.
