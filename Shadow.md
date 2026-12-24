# Opening recognition and exact local shadow sizes

**Draft for review, 24 December 2026 UTC.** The shadow theorem below is a paper calculation. It gives a necessary bound on omissions. A [separate Lean proof](StarOpening.md) now forces the balanced stars at the actual uncapped start. The [next two moves are also forced](ThirdStar.md), and the growing-game opening loses at this cap.

## Local extremum for Three

A move is an unordered triple of unlabelled rooted trees of size at least three, with cost the sum of the sizes. An embedding matches arms by a permutation and preserves meets injectively, allowing roots to move. The allowance starts at $t$ and increases by one per move. Let $E(Z)$ and $E^2(Z)$ be the distinct extensions one and two vertices larger. Write $S_j$ for the star on $j$ vertices, $P_j$ for the path and $U(T)$ for a new unary parent.

Suppose $t\ge13$ and $t=3m+j$, $j\in\{1,2\}$. Among all legal first pairs $X,Y$ of costs $t,t+1$,
$$
\min |E^2(X)|=30,\qquad
\min |E^2(X)\cup E(Y)|=36-j .
$$
**Both minima require the same unique first shape**, consisting of $j$ copies of $S_{m+1}$ and $3-j$ copies of $S_m$. At $t=844424930131967$ this means at least **34** omissions at cost $t+2$ in every optimum. Equality would force two stars of size $281474976710656$ and one of size $281474976710655$. The union counts exactly the omissions in a longest play because all remaining shapes of that cost are immediately affordable after the two moves.

### Counting one tree

Write $u(T)=|E(T)|$, $v(T)=|E^2(T)|$ also for individual arms. One new vertex is a leaf or a unary insertion. Two-unit extensions factor through intermediate ranks by [interpolation](ProfileResearch.md#1-passing-from-histories-to-ranks). With a unary root and child $C$ one has $u=1+u(C)$. At a branching root $u=2+\sum_C u(C)$ over distinct child types. The two extra types add a unary root or a root leaf, while changing a child preserves root degree. The multiset difference records which child was changed.

| Type | $u$ | $v$ |
| --- | ---: | ---: |
| Singleton | 1 | 2 |
| $P_2$ | 2 | 4 |
| $P_3,S_3$ | 3 | 8 |
| $S_n$, $n\ge4$ | 3 | 9 |
| All other $n\ge4$ | at least 4 | at least 11 |

For a star of degree $d\ge3$ count three unary-root outcomes, one new root with the star and a leaf, three degree-$d$ outcomes from extending one original leaf twice or two leaves once, one degree-$(d+1)$ outcome and one degree-$(d+2)$ outcome. At $d=2$ the new binary root duplicates a degree-$d$ outcome. The path $P_3$ occurs in eight of the nine five-vertex trees. Only $S_5$ excludes it. For a unary tree of size at least four, changing its child twice gives at least eight outcomes inductively. Adding one root leaf and changing the child once gives at least three more. At a branching nonstar choose a nonleaf child $C$. Count $u(T)\ge4$ outcomes under a new unary parent, $v(C)\ge4$ changes confined to that child, $u(C)\ge2$ changes there with one extra root leaf, and a double root leaf. These four groups have different root degrees.

### Counting the first move

If $X$ has three distinct arm types, changing a single arm twice contributes at least $3\cdot8$ shapes. For each pair, expand both once, requiring that neither old type remains in the changed pair. Unequal sizes allow at least two choices on the smaller arm and three on the larger. Equal sizes allow at least six unordered pairs from two three-element menus, with the minimum when the menus coincide. The missing original types identify the changed pair, so $v(X)\ge42$.

Otherwise $X=AAB$ with $|A|\ne|B|$. Denote the smaller and larger types by $C,D$. Subscripts denote evaluation. Then
$$
v(X)=v_A+v_B+u_Au_B+\binom{u_A+1}{2}
-\mathbf1_{D\in E(C)}u_D .
$$
The four terms change one arm twice, two different types once each, or the repeated type twice in different slots. The only overlap by size occurs for consecutive sizes when changing $C$ twice gives the same result as changing $C$ to $D$ and $D$ once. All $u_D$ such outcomes are possible by transitivity. This argument also works if the two copies are the smaller type.

If $A$ is a nonstar of size at least four, the formula gives at least $11+8+8+10=37$. If only $B$ is such a nonstar and $|A|\ge4$, it gives at least $9+11+8+6=34$. If $|A|=3$ then $|B|\ge7$ and no overlap is possible. For the remaining cases the table yields 32 if one size is three, 33 for nonconsecutive larger sizes, and 30 precisely for consecutive star sizes. The assumption $t\ge13$ excludes the pair of sizes three and four here.

### Adding the second move

Let $d=|E(Y)\setminus E^2(X)|$. This counts changes to $Y$ that leave $X$ unmatched. In general $d$ is at least the number of distinct types in $Y$. Indeed by Hall's theorem some collection of source occurrences has too few neighbouring slots. If even one slot is a neighbour, expanding it leaves the shortage and gives at least three distinct choices. Otherwise one source arm fits nowhere. For each target type, one of prepending a unary root and adding a root leaf still avoids that arm, by [the first extension test](Second.md#basic-facts). Changing different types gives distinct results. This settles $v(X)\ge34$ strictly, since $Y$ has at least two types when $j=1$.

**All-star $X$.** A star $S_k$ fits a tree exactly when its maximum outdegree is at least $k-1$. By sorted matching there is an arm size $k$ of $X$ where $Y$ has too few such arms. Only a type with maximum degree $k-2$ can repair this. If any type cannot repair it, that type contributes at least three live changes. Each other type contributes at least one, by inserting a unary root. If every type has degree $k-2=1$, all three arms are paths and one change cannot repair the three missing forks.

For maximum degree at least two, a star has two degree-preserving extensions and a nonstar has at least three. The unary-root addition and elongating a leaf differ by the initial unary length. For a unary tree a third choice adds a root leaf. In a branching nonstar use a nonleaf child. Two distinct changes inside this child preserving the whole maximum are elongating a leaf and either adding a unary parent to the child if it branches somewhere, or adding a leaf at its own root if it is a path. Together with a unary root above the whole tree these suffice.

Consequently $d\ge4$ for at least two target types. If $X$ is balanced, this improves to $d\ge5$ for two or more types. Indeed $k\ge4$, each type contributes at least two, and at most one type of maximum degree $k-2$ is a star. For a single target type $T$, necessarily $j=2$ and $|T|=m+1$. For balanced $X$, $T$ cannot be a star since $Y$ is legal. None of the three copies contains $S_{m+1}$ and one change cannot supply two such copies, so $d=u(T)\ge4$. For unbalanced $X$ the same threshold reasoning gives $d\ge2$ if $v(X)=33$. If $v(X)=32$, a size-three arm forces either one star larger than $m+2$ or two stars larger than $m+1$, so one change cannot repair the size shortage and $d\ge3$.

**$X$ includes $P_3$ and a star $S_k$, $k\ge5$.** Here $v(X)=32$. The single-type argument by size just given still applies. Suppose $Y$ has at least two types. If it lacks enough arms containing $S_k$, the same degree argument gives $d\ge4$. If it lacks enough arms containing $P_3$, any already suitable arm gives three changes and a missing arm is a star which can gain a root leaf without gaining a path. If all arms are stars, repair requires a single $P_3$ in $X$ and the two unchanged stars must have sizes at least $k$. As $Y$ costs $2k+4$, only an arm of size at most four can then repair the match. This again leaves three changes on one larger type and a root leaf on the smaller one. Finally, if each individual demand is met, their union is deficient by Hall. A slot meeting both demands exists and its arm is a nonstar of size at least four. At least four of its changes preserve the shortage.

**Attainment.** For $j=1$, write $A=S_m$, $B=S_{m+1}$. Take $X=AAB$ and $Y=A,U(A),U(A)$. Exactly two of its seven changes create the required larger star, by adding a leaf at the root of either type's copy of $A$. Thus $d=5$. For $j=2$ choose $X=ABB$ and three copies of $U(A)$ for $Y$, giving $d=4$. This completes the local calculation.

**Uniqueness at the actual allowance.** When $j=2$, joint equality needs $Y=T,T,T$ with $u(T)=4$. For $|T|=m+1\ge5$, the recurrence gives only $U(S_m)$ or a branching root with all children equal to $P_2$. The second option has odd size. At the actual even size $281474976710656$ only $U(S_m)$ remains. Hence a longest play omitting exactly 34 shapes would have a uniquely determined pair and omitted set.

**How to test the candidate.** At a cap of $t+2$ the length after maximizing the continuation is the size of the entire eligible family through the cap minus $u(X)$ and the joint loss, since the survivors can all be played in descending cost. Here $u(X)$ sums the one-step counts over distinct arm types. It is at least six since $3\nmid t$, and equals six at the balanced stars. The full-cost assumption is automatic for a capped optimum. A cheaper first move admits an affordable strict extension immediately before it. After the first move, a cheaper second move also admits such an extension avoiding the first, by the two-extension lemma at cost $t$, by two distinct lifts at $t-1$ and by size below $t-1$. These insertions respect the cap. Hence the displayed pairs are optimal under this cap. A proof for the uncapped game would have to show that no larger initial omission can buy a better continuation. See [what changes at the following cap](Lookahead.md) and [a failure of compression](Macaulay.md).

**Finite checks.** We used [the pruning enumerator](tools/two_moves.py) to minimize both objectives, skipping $Y$ when $v(X)>35$. The independent reviewer also checked the argument and the two smallest rows. These finite checks do not optimize the uncapped game.

| $t$ | Number of first shapes | Minimum first shadow | Minimum joint loss | Minimizing ordered pairs |
| --- | ---: | ---: | ---: | ---: |
| 13 | 484 | 30 | 35 | 1 |
| 14 | 1469 | 30 | 34 | 2 |
| 16 | 13053 | 30 | 35 | 1 |
| 17 | 38268 | 30 | 34 | 1 |

Run `python3 -B tools/shadow.py` with assertions enabled. [OpeningSix.ceilingMax](TreeThree/OpeningSixCap.lean) proves the one-step result and [SecondCap.three](TreeThree/SecondCap.lean) proves the conditional count at the next step. The numerical two-step estimates above are still paper results.
