# Three at a cap of t+3

**Draft, 24 December 2026 UTC.** The two small cases have separate computational checks. An independent audit checked the case splits and the shift, and a second program evaluated the reduced cases directly at the actual start. The general reduction remains a paper argument. [Second.threeCosts](TreeThree/SecondThird.lean) proves full costs for the first three moves when present. The counts below have no Lean certificate.

The proposed result is that a local optimum at one cap can lose at the very next cap, including at the starting allowance $844424930131967$. These are paper arguments and finite checks. A [separate Lean proof](StarOpening.md) now determines the uncapped first move at that start. It rules out both proposed three-step winners as real openings.

## Reproducible finite crossing

Three uses unordered triples of unlabelled unordered rooted trees. Each arm has at least three vertices, cost is total size, and embeddings injectively preserve meets with root movement and a permutation of arms. No earlier move may embed in a later one. At cap $R$, move $i$ starting at zero has allowance $\min(t+i,R)$. Loss is the number of eligible shapes through $R$ minus the length. Let $E$ give all distinct one-vertex extensions. Write $S_n$ for the star on $n$ vertices, $P_n$ for the path and $U$ for adjoining a unary parent. Superscripts on arms denote multiplicities.

At $t=3m+2\ge14$ put $A=S_m$, $B=S_{m+1}$ and $D=U(A)$. At cap $t+2$ the [two-step result](Shadow.md) gives minimum loss $6+34=40$, requiring $X=AB^2$. The second move $Y=D^3$ always attains it. For even $m$ there is one additional possibility, three copies of a root with $m/2$ children all of type $P_2$.

At cap $t+3$, [cross.py](tools/cross.py) checks the two smallest starts by enumerating all possible first shapes and pruning only by lower bounds on the loss. Run `python3 -B tools/cross.py` from the repository root.

| Start | Candidates at $t$ | Candidates at $t+1$ | Minimum loss | Winning ordered prefixes |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 1,469 | 4,427 | 199 | 2 |
| 17 | 38,268 | 111,201 | 199 | 2 |

Both starts have exactly the same winning pattern, with $C=S_3$ or $C=P_3$.
$$
X=C^2 S_{3m-4},\qquad Y=B^3,\qquad Z=A S_{m+2}^2 .
$$
This costs one extra omission at cap $t+2$. At cap $t+3$ the losses by rank are $6,35,158$. The formerly optimal $AB^2,D^3$ instead gives $6,34,160$ at $m=4$ or $6,34,161$ at $m=5$ with its best third move. Its two minimizing third moves in both cases are $A^2 S_{m+4}$ and $D^2 S_{m+2}$. No minimizing first shape survives the change of cap.

### Why full prefixes suffice

In any longest play at cap $t+3$ or higher, the first three moves have costs $t,t+1,t+2$. A cheaper first move admits a strict one-step extension immediately before it. A cheaper second move admits one avoiding $X$ by [SecondLift.above](TreeThree/SecondLiftAll.lean) at cost $t$, by at least two choices at $t-1$ and by size below that. A third move $W$ costing at most $t$ admits such a lift too. At cost $t$ at most one of its two $X$-avoiding lifts equals $Y$.

For $|W|=t+1$, write $E_X(W)$ for the extensions avoiding $X$. A lift outside $E_X(Y)$ works. Otherwise $E_X(W)$ is strictly contained in $E_X(Y)$ by [Second.sameLive](TreeThree/SecondSupport.lean), since $W,Y$ are distinct survivors. Choose $H$ in the difference. Replace $X,Y,W$ by $X,W,H,Y$. The new shape avoids $X,W$, and it cannot enter the old tail because it contains $Y$. This contradicts optimality. All insertions respect the cap.

In the constrained case $X=AB^2,Y=D^3$, no swap is needed. A distinct $W$ of cost $t+1$ with at least two types has at least five lifts avoiding $X$ by the two-step argument, whereas $Y$ has four. If $W$ has a single type it differs from $D$, so its extensions cannot contain two unchanged copies of $D$. The same reasoning applies to the other minimizing pair for even $m$.

For a legal full prefix set
$$
H_1=E(X),\quad H_2=E^2(X)\cup E(Y),\quad H_3=E^3(X)\cup E^2(Y).
$$
The minimum loss with that prefix at cap $t+3$ is exactly
$$
|H_1|+|H_2|+|H_3|+|E(Z)\setminus H_3|.
$$
The full allowance is now available. Every remaining shape outside the forbidden sets can be taken in descending cost. Interpolation through intermediate ranks follows by leaf addition and unary insertion, including above the root. These are all the one-step operations. Any $Z$ with no lift in $H_3$ adds at least six because $3\nmid t+2$ forces two arm types. The small-start script inspects every parent of $H_3$ and falls back to the entire layer if six further losses still allow a tie. No greedy choice is used.

## Addendum. Uniform reduction to finitely many checks

**Computer-assisted claim.** For every $m\ge4$ the displayed two winning prefixes are the complete list at cap $t+3$ and loss is exactly 199. The constrained choice $AB^2,D^3$ has minimum 201 for $m\ge5$ and 200 for $m=4$, with the same two minimizing third moves as above. The earlier numerical consequence was that any uncapped optimum omits at least 199 eligible shapes through $t+3$. The [direct enumeration after the stars](AfterStars.md) now yields at least 201 at the actual start. The [two delays applied to move three](AfterStars.md#applying-both-delays-to-both-moves) now leave only $AB^2,D^3,D^2 S_{m+2}$ at 201 in that uncapped calculation. [The first three moves are now forced](ThirdStar.md), giving 211 by direct enumeration and excluding 201. The two constrained equality cases for the frozen game are unchanged. The loss expression counts mandatory omissions even without any cap. An optimum also selects every other eligible shape through $t+3$ because it is immediately affordable after $Z$ and could otherwise be inserted immediately before the first remaining shape embedding into it, or appended if there is none. Transitivity ensures legality, as in [Maxed.initial](TreeThree/Insertion.lean).

At the actual start $m=281474976710655$ the third move under this cap has three star sizes $281474976710655,281474976710657,281474976710657$. Its first move includes a star on $844424930131961$ vertices. Extending the cap further may change all these choices.

### 1. Single-arm counts

Let $u,v,w$ count distinct extensions by one, two and three vertices. For a triple write $b(X)=u(X)+v(X)+w(X)$, a lower bound on loss before the contribution of $Y,Z$. The following inequalities strengthen the [earlier two-step table](Shadow.md).

| Arm | $u$ | $v$ | $w$ |
| --- | ---: | ---: | ---: |
| $P_3,S_3$ | 3 | 8 | 19 |
| $S_4$ | 3 | 9 | 25 |
| $S_n,\ n\ge5$ | 3 | 9 | 26 |
| Other $n\ge4$ | $\ge4$ | $\ge13$ | $\ge37$ |

A three-vertex path is absent only from stars and a three-vertex fork only from paths. The numbers of rooted unordered trees at sizes 4, 5 and 6 are 4, 9 and 20, obtainable by partitioning the child sizes. For a star of degree $d\ge3$, the third step gives nine unary-root outcomes. A new branching root above the original star yields three choices with an extended star and a leaf, one with the star and $P_2$, and one with the star and two leaves. When the root has degree $d,d+1,d+2,d+3$ and realizes the original star there are $7,3,1,1$ outcomes respectively. At degree $d$, partition the three surplus vertices over the children as $3$, $2+1$ or $1+1+1$, giving $4,2,1$ choices. The only overlap is at $d=3$ for the new ternary root over the star and two leaves.

For $U(T)$, $|T|\ge3$, count changes at the original child, plus side children at the root. This gives $v\ge v(T)+u(T)+2$ and
$$
w\ge w(T)+v(T)+2u(T)+2+1+1 .
$$
For the last inequality the side forest consumes $0,1,2,3$ vertices. With two side vertices use one $P_2$ or two leaves. With three use either tree of size three, a leaf and $P_2$, or three leaves. The designated child is largest, with a possible tie only when there is a single side tree of size three. This yields the required bounds by induction.

At a branching nonstar root of degree $d$, choose a nonleaf child $T$ and count disjoint groups by root degree. With one fresh unary parent use the previous step's count on the whole tree. Otherwise add root leaves and use the remaining budget inside $T$. Thus
$$
v\ge u+v(T)+u(T)+1,\qquad w\ge v+w(T)+v(T)+u(T)+1 .
$$
These suffice for $|T|\ge3$. If all nonleaf children are $P_2$, use $u(P_2),v(P_2),w(P_2)=2,4,9$. With at least two copies, changing two of them adds three unordered outcomes to $v$, and changing them by two and one adds eight to $w$. With just one copy there is also a leaf. Then $u\ge5$, and changing that leaf and the copy once each adds two outcomes, giving $v\ge14$. At the next step, changing that leaf once and the copy twice adds four outcomes. Changing that leaf twice and the copy once adds three by unordered pairs of size-three trees. These are disjoint by child sizes and give $w\ge37$.

### 2. Reducing the first shapes

Suppose $X$ has three different arm types. Then $u\ge9,v\ge42$ by the two-step argument. For $w$, changing one arm alone gives at least $3\cdot19$. For each pair, consider growing the two arms by two and one in either order, excluding either original type from both output slots. This identifies the changed pair by the missing original types, even if the third type is duplicated. For equal sizes one allocation gives at least $8\cdot3=24$ shapes. For sizes differing by one the allocation leading to equal final sizes gives at least $8\cdot3-3=21$ after unordered collisions. The other gives at least $2\cdot8=16$. With larger difference there are at least $7\cdot3+3\cdot8=45$. At most one pair has equal sizes since $3\nmid t$. Therefore $w\ge57+24+2\cdot37=155$, already giving $b>199$.

Otherwise $X=R^2 S$ with $r=|R|$, $s=|S|$, $s-r\equiv2\bmod3$. Write $c_R=\binom{u_R+1}{2}$. The one-step count is $u_R+u_S$ and the two-step count is
$$
v_R+v_S+u_Ru_S+c_R-\mathbf1_{s-r=-1,\ R\in E(S)}u_R.
$$
For the third step start with
$$
W=w_R+w_S+u_Rv_R+u_Sv_R+u_Rv_S+c_Ru_S .
$$
These six terms allocate the three units to $(R,R,S)$ as $(3,0,0),(0,0,3),(2,1,0),(2,0,1),(1,0,2),(1,1,1)$. Sorting the three final sizes gives the following corrections.

* At $s-r=2$ only the first and fourth allocations can overlap, in at most $u_S$ outcomes when $R$ grows to $S$.
* At $s-r=-1$ the second and fourth can overlap in at most $v_R$ outcomes. In the fifth, two grown arms have equal size, so at most $\binom{u_R}{2}$ duplicates arise by swapping common outcomes. That allocation can overlap the sixth only when $S$ grows to $R$, in at most $c_R$ more. Thus $w\ge W-v_R-u_R^2$.
* At $|s-r|\ge4$ all six size profiles are disjoint, and $w=W$.

In the first two cases the corrections are exact for stars by transitivity. If at least one type has size at least four and is a nonstar, the table gives $w\ge170$ and $u+v\ge41$. For the adjacent cases both sizes are at least four by $t\ge14$. The expression $W-v_R-u_R^2$ is increasing in both $u$ variables since $u_S\ge3$. For the separated case even with the other arm of size three the lower bound on $w$ is 175.

For two stars each of size at least four with gap at least four, $b\ge189$. We show $Y$ adds at least 12. If all three arms of $Y$ have the same type, each has size $m+1$. Either $s\ge m+4$ or $r\ge m+2$. A change confined to one slot by at most two cannot meet the larger single demand or both repeated demands. This yields $u+v\ge12$ for that type alone.

For two or more types, define capacity as one plus maximum outdegree. Since a star embeds exactly when its size is at most the capacity, a threshold $k$ among the two original star sizes has too few qualifying slots in $Y$. For each type use at least two one-step and four two-step changes leaving this deficit. If a slot already qualifies, any changes in it work. Otherwise keep degree at most $k-2\ge2$. On a tree with a branch somewhere, including one below a unary root, prepend a unary parent or elongate a leaf. The two-step changes are these same two outcomes under a fresh unary parent, or replacing one original leaf by $P_3$ or $S_3$. They differ by initial unary length and branching. On a path use the longer path and the path with an extra leaf at the root. For the two-step case take the longer path, or add a leaf at any of three distinct nonleaf positions including the root in the path one unit longer. The different original types give disjoint single-slot changes. Thus $b$ plus these contributions exceeds 199.

The remaining first moves and their initial losses are as follows.

| $X$ | $b$ |
| --- | ---: |
| $AB^2$ | $169-\mathbf1_{m=4}$ |
| $A^2 S_{m+2}$ | $187-\mathbf1_{m=4}$ |
| $C^2 S_{3m-4}$ | 176 |
| $C S_{(3m-1)/2}^2$ for odd $m$ | 179 |

Here $C$ is $S_3$ or $P_3$.

### 3. Bounding second shapes and checking the boundary

If $E^2(Y)$ misses $E^3(X)$ entirely then $E(Y)$ misses $E^2(X)$ too, by extending any common shape. Thus $Y$ adds its full $u(Y)+v(Y)$. With at least two types this is at least 34. Indeed two types contribute at least $6+16$ from single-slot changes, at least six two-slot outcomes changing the repeated type twice and six changing both types. If the two sizes are equal the unchanged arm distinguishes the latter two cases and unordered collisions remove at most three among two three-element menus. If sizes differ the earlier two-step formula gives at least 29 for $v$ alone. Three types are easier.

For $Y=T^3$ the added loss is $u_T+v_T+\binom{u_T+1}{2}$. This is 18 for the star $T=B$ and at least 27 otherwise. Consequently only the last two rows need the star case added to the finite check. The first row excludes $B^3$ by legality. For nonstars only the first row needs care, and $u_T\ge5$ already adds at least 33. When $u_T=4$ the [two-step classification](Shadow.md) gives $T=D$ or a root with $m/2$ identical $P_2$ children. In the first case extending two copies to $U(B)$ witnesses intersection with $E^3(X)$.

For the $P_2$ child case, $v_T\ge16$. Count four unary-root outcomes, a new binary root over $T$ and a leaf, seven of unchanged degree by extending one or two children, three of degree one greater by adding a $P_2$ or a leaf plus one altered child, and one with two extra leaves. Thus $Y$ adds at least 30 when the shadows are disjoint. Each of at least two types of $Z$ admits a unary parent. This preserves avoidance of both $X,Y$ since every required arm has a branching root. Hence the loss is at least $168+30+2=200$.

It remains to check all legal $Y$ with $E^2(Y)\cap E^3(X)\ne\varnothing$ and the indicated extra star cases. Starting from the table, [lookahead.py](tools/lookahead.py) takes every two-step predecessor of $E^3(X)$, adds the stated extras and removes $E(X)$. For each resulting $Y$ with partial loss at most 199 the script checks that six additional losses preclude a tie. It then suffices to inspect every immediate predecessor of $H_3$ outside $H_2$. The tests check all scores against 199, the complete set of equality cases and both best third moves for $AB^2,D^3$. Run `python3 -B tools/lookahead.py` with assertions enabled. The script imports the operations in [cross.py](tools/cross.py), including the pruning routine in [tools/two_moves.py](tools/two_moves.py).

### 4. Why $4\le m\le45$ suffices

Any arm examined by the boundary check descends from an initial arm by at most three growths, two prunings, two growths, one pruning and one growth in that order. The extra $B^3$ cases use a shorter route. There are at most six growths and nine operations in total. Each ordinary initial arm has size three. The others are large stars for $m\ge45$. Each such star of size $n$ retains its centre with between $n-10$ and $n+5$ direct leaf children, since each operation changes that count by at most one. A leaf deletion or unary contraction cannot remove the centre. No other vertex has more than nine children. Thus these centres are recognizable from the shape itself.

In the first two rows all large initial sizes have the form $m+c$ and transform by the same shift. In the last two rows there may be two distinct rates, the large star in $X$ and the extra $B$ in $Y$. Their initial sizes differ by at least 21 at $m=45$, and the gap cannot shrink as $m$ grows. Consequently their direct-leaf-count ranges are disjoint and the rate is identifiable. Changing 45 to any larger eligible $m$ adds the prescribed number of indistinguishable leaf children at each large centre. This transformation preserves and reflects equality of shapes. It commutes with each single growth or pruning up to isomorphism because there are always many such leaves available, each operation uses at most one of them, and the size-three cutoff cannot become active on these arms. The same argument in reverse gives all generated shapes back. The roots of the fixed small arms and their descendants need no change. The last row is only used at odd $m$. Thus the representative $45$ covers every larger start for the relevant rows. The direct checks at $4,\ldots,45$ all passed.

These checks use ordinary Python arithmetic and equality of finite tuples. They are outside Lean’s kernel and leave the larger-cap continuation question open.

### 5. Checking the large boundary directly

Run `python3 -B tools/compressed.py`. The [independent program](tools/compressed.py) stores children by shape and multiplicity, with no expansion of a large star. It checks the reduced first rows at $4\le m\le48$ and at $281474976710655$ and its successor. It also includes the extra equal-arm candidates on every row where they are defined. At the actual start the six rows in program order admit 370, 562, 171, 369, 171 and 369 second candidates. The two rows starting with a repeated size-three arm give losses $6+35+158$. The summaries match $m=45$ exactly.

This verifies the boundary arithmetic without shifting the actual instance. It still assumes the first-shape reduction and the exclusions of disjoint shadows above. The shift for the original program applies to the original rows. The extra equal-arm checks in the second program need no shift. Neither program searches the uncapped game.
