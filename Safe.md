# Replaying the common continuation

The [HighFan construction](HighFan.md) gave one very long sequence starting at turn 8. [T5](T5.md) lets us start a related sequence at turn $8{,}589{,}934{,}594$. A later start permits larger trees. The key is to **replace each existing move by a sequence of two-colour trees**. This costs 19 extra vertices of initial allowance. The result can be used again. The available allowance pays for $452{,}101{,}820$ repetitions.

This note concerns a lower bound for Friedman's uppercase $\mathrm{TREE}(3)$. It gives no exact evaluation or claim of priority.

Lean verifies the bound and the strict comparisons in [SafeBound](TreeThree/SafeBound.lean). The [later hierarchy](BoostNext.md) verifies both extensions with modified costs.

## The bound

Write $f^{[k]}(x)$ for $k$ applications of $f$ starting at $x$, with $f^{[0]}(x)=x$. Let $w(x)$ be the longest legal one-colour sequence starting at turn $x+1$. Let $n$ be `HighFan.count` minus seven. The three functions used below are

$$
g(m)=w^{[m]}(1),\qquad
p_n(x)=g^{[x]}(n),\qquad
j_n(m)=p_n^{[m]}(0).
$$

These are `gain`, `pay` and `jump` in [SafeGrowth](TreeThree/SafeGrowth.lean) and [SafeRamp](TreeThree/SafeRamp.lean). One application of $j_n$ takes an existing sequence length $m$ and applies $p_n$ once for **each move**. Within one replay the first two updates take $0$ to $n$ and then to $g^{[n]}(n)$. The number of updates in the next replay grows with the newly proved length.

With $d=452{,}101{,}820$, set

$$
C=8{,}589{,}934{,}593+j_n^{[d]}(n).
$$

[SafeBound.lower](TreeThree/SafeBound.lean) gives $C+w(C)\le\mathrm{TREE}(3)$. This expression is a symbolic bound. It does not require evaluating $w$ at any of the large inputs.

## Which sequences can be reused?

At turn $t$ a tree may have at most $t$ vertices. Write $X\preceq Y$ when there is an injective, label-preserving and meet-preserving embedding, which may send the root below the target root. A legal sequence forbids $X\preceq Y$ for every earlier $X$ and later $Y$. Let $P(t,S)$ be the largest legal length from turn $t$ using only trees in $S$.

Write 0 for blue, 1 for green, and $G$ for a green root with the indicated children. In the two-colour part, turns 2 and 3 play $00$ and $0(1,1)$. The two fourth moves considered here are the fork $F=01(1,1)$ and the path $L=0111$.

* [Safe](TreeThree/DGoal.lean) consists of trees containing blue and avoiding all four patterns. These trees can follow either fourth move.
* [Low](TreeThree/SafeLow.lean) further excludes the three-vertex tag $\tau=011$. A blue vertex in a Low tree is a leaf or has just a single green leaf as its child.

[HighFan.tail](TreeThree/HighFan.lean) supplies at least $n$ terms starting at 8, each containing blue and avoiding [six opening trees](TreeThree/SpineJoin.lean). Those six include all five patterns above. Consequently [SafeSeed](TreeThree/SafeSeed.lean) proves $20\le n\le P(8,\mathrm{Low})$. The same $n$ supplies the initial Safe sequence and the independent Low sequences below.

## A first replay costing three vertices

For $X$ in Safe and a one-colour tree $U$ drawn in green, use $G(X,U)$. Its size is $1+|X|+|U|$. It stays in Safe and also preserves Low membership. An embedding between pairs forces the first components to compare because $X$ contains blue. With identical first components it forces the second components to compare too. Here a dive means embedding the entire source pair inside one target branch. A dive into the same first component would be too large. These facts are proved in [SafePair](TreeThree/SafePair.lean) and [SafeGrowth.lowWrap](TreeThree/SafeRamp.lean).

For a source tree of size at most $t$, start at $t+x+2$ with $x\ge1$. Hold $X$ fixed and run a one-colour sequence from $x+1$, obtaining $w(x)$ terms. Afterward, the clock is at least $(t+1)+w(x)+2$, enough to repeat with input $w(x)$ for the next source term. Starting from $x=1$ and retaining just the last block's length gives

$$
0<m\le P(t,S)\quad\Longrightarrow\quad g(m)\le P(t+3,S)
$$

for either family $S$. [SafeGrowth.both](TreeThree/SafeGrowth.lean) uses this alone to fit $2{,}863{,}311{,}528$ iterations of $g$ after the T5 opening.

The second construction uses the same replay inside Low. The estimate $g(z)\ge3z+1$ for $z\ge20$ turns one extra replay into the budget for the next block. Specifically, [SafeGrowth.paid](TreeThree/SafeRamp.lean) proves

$$
P(8+3(x+1),\mathrm{Low})\ \ge\ g^{[x+1]}(n)
\ \ge\ 3p_n(x)+1
$$

for every $x\ge0$. The first inequality is the repeated replay, and the second uses $p_n(x)\ge x+20$.

## Keeping the branches distinct when both contain blue

The simple pair $G(X,A)$ fails when $A$ also contains blue. For example $G(01,0)$ and $G(0,01)$ are isomorphic by a swap, although $01\npreceq0$. Both right branches satisfy Low. This example is checked by hand.

[SafeMark](TreeThree/SafeMark.lean) instead uses

$$
M(X)=G(\tau,\tau,X),\qquad B(X,A)=G(M(X),A).
$$

The marker has three children. For $X$ in Safe and $A$ in Low, the box $B(X,A)$ is in Safe and has size $|X|+|A|+8$. Each of the two tags costs three vertices and the two green roots cost one each.

A comparison $M(X)\preceq M(Y)$ implies $X\preceq Y$. In a root match, if $X$ goes into a tag, a source tag must enter $Y$ because the three children are assigned bijectively. Transitivity gives $X\preceq\tau\preceq Y$. A dive into a tag is too large, so any dive goes into $Y$.

In a box comparison, the marked branch cannot enter the Low branch, since the latter avoids $\tau$. Root matching therefore compares both branches. A dive into $M(Y)$ still forces $X\preceq Y$ and is impossible when $X=Y$ by size. The proof uses both implications

$$
B(X,A)\preceq B(Y,A')\quad\Longrightarrow\quad
X\preceq Y\quad\text{and}\quad (X=Y\ \Longrightarrow\ A\preceq A').
$$

The first implication rules out comparisons between different blocks and the second rules them out within one block. Requiring $A\preceq A'$ unconditionally would be false. Take $X=0$, $A=01$, $A'=0$ and $Y=B(X,A)$. The entire earlier box occurs inside the later one, yet $01\npreceq0$. This example is also checked by hand.

## Where the 19 extra vertices go

[SafeGrowth.blocks](TreeThree/SafeJump.lean) formalizes the following calculation. For a source term of size at most $t$, take the Low block above at input $x$. The initial allowance needed is

$$
t+8+\bigl(8+3(x+1)\bigr)=t+19+3x.
$$

After at least $3p_n(x)+1$ terms the clock has reached at least $(t+1)+19+3p_n(x)$. The extra one pays for advancing the source by one turn. We can therefore use $p_n(x)$ as the next input. Beginning with $x=0$ and applying this update $m$ times yields

$$
m\le P(t,\mathrm{Safe})\quad\Longrightarrow\quad
j_n(m)\le P(t+19,\mathrm{Safe}).
$$

The estimate discards surplus turns and makes no assumption about the structure of an optimal continuation.

## Comparing the two replays

The three-vertex replay fits more times in the same initial allowance. [SafeGrowth.jumpMany](TreeThree/SafeCompare.lean) explains why the 19-vertex replay gives the larger bound. For $n\ge20$ and $m\ge2$ write $y_i=p_n^{[i]}(0)$. Each update adds at least 20. Thus $y_{m-1}\ge m-2+20=m+18$, and

$$
j_n(m)=g^{[y_{m-1}]}(n)\ \ge\ g^{[m+18]}(n)\ \ge\ g^{[18]}(m).
$$

The last step uses $g^{[m]}(n)\ge m$ and monotonicity of $g$. Over $d$ repetitions this gives at least $18d=8{,}137{,}832{,}760$ iterations of $g$, strictly improving on $2{,}863{,}311{,}528$.

[SafeBound.compareFirst](TreeThree/SafeBound.lean) compares directly with the earlier [HighFan](HighFan.md) bound, $n+7+w(n+7)$. Even the first jump exceeds this quantity. Since $g(z)>z$ and $g(z)\ge w(z)$ for positive $z$, we have $g^{[8]}(n)\ge w(n+7)$. One more application gives at least $3w(n+7)+1>n+7+w(n+7)$. This uses only nine of the eighteen iterations from [SafeCompare](TreeThree/SafeCompare.lean). [SafeBound.growth](TreeThree/SafeBound.lean) combines both comparisons.

## Returning to the three-colour game

[T5.both](TreeThree/T5.lean) supplies $2^{33}-3$ moves starting at turn 5 after either fourth move. Every one contains the other fourth pattern. No preliminary move can therefore obstruct a Safe continuation beginning at $b=2^{33}+2$. The calculation

$$
b-8=19\cdot452{,}101{,}820+6
$$

allows $d$ replays from turn 8 and leaves six turns of unused starting allowance. Those six turns need no filler moves because a legal sequence can start later.

[SafeBound.both](TreeThree/SafeBound.lean) proves the same estimate for each of the two residual lengths. [DTwo.colour](TreeThree/DTwo.lean) takes their maximum in the colour game. Counting the first four moves and the $2^{33}-3$ preliminary moves gives $2^{33}+1=b-1$ before the Safe sequence. All two-colour terms contain blue, so a green-only sequence can follow. [FundingTail.protect](src/FundingTail.lean) supplies this final step at the correct starting turn. The argument applies to both fourth moves without deciding which yields the longer continuation.

## Possible extensions

The following proposals are retained for comparison with the verified [diagonal replay](BoostNext.md). Its markers use odd numbers of tags and satisfy a stronger invariant.

### A smaller marker

Using only one copy of $\tau$ in the marker would reduce the initial allowance from 19 to 16. The lemma `SafeMark.cancel` in [SafeMark](TreeThree/SafeMark.lean) covers one tag. The [16-vertex replay](TreeThree/BoostNextCheap.lean) is now verified on the unrestricted Safe family. The current marker has arity three, distinguishing it from binary vertices for possible later constructions.

### A hierarchy indexed by the number of tags

This is a proposal, with no formal claim of a stronger bound. Write $Q_i=G(\tau^{2i+2})$ for a green root with $2i+2$ separate copies of the tag as children. Take $S_0=\mathrm{Low}$. For $i\ge1$ let $S_i$ consist of Safe trees avoiding $Q_i$. The families increase, and every $S_i$ excludes $Q_i$, including at zero.

The proposed marker is $M_i(X)=G(\tau^{2i+2},X)$. For $X$ in $S_{i+1}$ and $A$ in $S_i$, use $G(M_i(X),A)$. The marker contains $Q_i$, so it cannot enter the side branch $A$. Both new roots have fewer than $2i+4$ children, which would rule out matching the root of $Q_{i+1}$ there. The old components and tags also avoid $Q_{i+1}$. This suggests replay inside $S_{i+1}$ while using blocks from $S_i$.

The candidate functions and costs are

$$
J_0=g,\qquad \pi_i(x)=J_i^{[x]}(n),\qquad
J_{i+1}(m)=\pi_i^{[m]}(0),
$$

$$
e_0=3,\qquad
e_{i+1}=e_i+8+3(2i+2)+2,\qquad
e_i=3i^2+13i+3.
$$

Here $\pi_i$ uses the level as subscript, with the original seed $n$ held fixed. The first level recovers $j_n$ and cost 19 on a more restricted class of sources. For the next level the cost formula reserves $8+e_i(x+1)$ for the side branch and $3(2i+2)+2$ for tags and roots. A block would need at least $e_i \pi_i(x)+1$ terms.

A proof would have to establish closure and reflection at every level, and check the block lengths as $e_i$ grows. A possible route is to prove $J_i(z)\ge g(z)$ for $z\ge20$ and use [FanGuard.quartic](TreeThree/FanGuardGrowth.lean) to obtain $g(z)\ge z^4\ge e_i z+1$ for $z\ge n\ge e_i$. The cost formula alone allows $e_{53{,}507}+8\le 2^{33}+2$. This arithmetic does not establish the corresponding replay or its advantage over repeated level-one jumps.

## Reproduction

Run `. ./env.sh` and `LEAN_NUM_THREADS=2 lake build TreeThree.SafeBound` from the project root. The reported dependencies for `SafeBound.play`, `both`, `colour`, `lower`, `growth` and `comparison` are `propext`, `Classical.choice` and `Quot.sound`.
