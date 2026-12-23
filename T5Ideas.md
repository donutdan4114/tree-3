# Save one unrestricted side branch

**Lean result.** After either fourth move, the side branch can carry
the entire shared game from budget 10, followed by an all-green game.
The shared game can then be started again with the enlarged budget.
A further two-side construction below has only a paper argument and
small tests. Neither result determines the better fourth move.

Use the [T5 notation](T5.md). Write $S$ for the common family Safe
and $O$ for $S$ together with all-green trees. Let $P(t,A)$ denote
the maximum length in family $A$ from turn $t$. Write $w(x)$ for
the one-colour length starting with $x+1$ vertices.

## Verified construction

The [original warmup](TreeThree/T5.lean) plays $G(T_3,T_1)$ and
$G(T_3,P_3)$ on turns 7 and 8. The latter excludes $G(T_3,H)$ for
every all-green $H$ containing a three-vertex chain. To keep every
single side branch available, use at least two sides throughout.

Play $T_4,G(G(T_3))$ and then $G(T_3,\ldots)$ with these extra children.

| Turn | Extra children |
|---:|---|
| 7 | $0,0$ |
| 8 | $0,P_2$ |
| 9 | $0,1,1,1$ |
| 10 | $0,1,1$ |
| 11 | $0,1$ |
| 12 | $P_2,P_2,P_2$ |
| 13 | $P_2,P_2,1,1,1$ |
| 14 | $P_2,P_2,1,1$ |

At turn 15 begin $G(T_3,H)$ with $H\in O$. The tag forces
alignment of the green roots, occupies the tag position and leaves
the single side arm to match. There are no restrictions on the shape
of that arm beyond membership in $O$. Its budget starts at 10.

[The front](TreeThree/T5WideFront.lean) checks all ten moves and their
separation from the subsequent terms. [The replay](TreeThree/T5Wide.lean)
proves, for every $n\le P(10,O)$,

$$
  10+n+P(15+n,S)\le \min\{L_D(F),L_D(L)\}.
$$

Moreover $P(10,O)\ge P(10,S)+w(9+P(10,S))$. The added all-green game
is independent because every term of $S$ needs a zero. All the
preceding moves contain $T_3$, so one can begin the final $S$ game
without restrictions from the previous moves.

## Two independent sides, proposed

Keep turns 5 and 6 as before. Replace the remaining warmup by these
side forests. Multiplicities denote distinct children.

| Turn | Extra children besides $T_3$ |
|---:|---|
| 7 | $0,0$ |
| 8 | $0,1,1$ |
| 9 | $1,1,1,1$ |
| 10 | $P_2,P_2,1$ |
| 11 | $P_4,1,1$ |
| 12 | $G(P_2,P_2),1,1$ |
| 13–38 | $G(G(1^m),1^b),1,1$ |
| 39–70 | $G(1^b),1,1$ |

At turns 13, 14, 17 and 24 set $m$ to 4, 3, 2 and 1 respectively.
In each block initialize $b=t-9-m$ at its entry turn $t$ and run it
down to zero. At turn 39 initialize $b=31$ and run it down to zero.

After the first two rows of the table there are no side zeros.
After turn 9 at most three side arms remain, then only one of these
can have more than one vertex. Turn 11 excludes height four measured
in vertices. Turn 12 excludes two nontrivial branches at one node.
In the next four blocks the comparison of the long side trees forces
their roots to match, since they have height three and a proper
subtree has smaller height. The unique child with children must
match its counterpart. This compares $m$ and $b$. The final block
drops to height at most two and decreases in size.

From turn 71 use $G(T_3,H,A)$, where $H\in S$ and $A$ is arbitrary
all-green. Turn 7 cannot enter since just one side carries a zero.
All subsequent preliminary trees have at least three sides. A
comparison now requires both $H\preceq H'$ and $A\preceq A'$.
The unique large tag uses its own arm and $H$ cannot enter $A'$.
Thus each term of an $S$ play can carry a whole all-green play.

For example, given $n$ legal $S$ moves from turn 63, replay them in
order, starting the first green block at budget 2. If a block starts
at green budget $x+1$, it lasts $w(x)$ turns and the next block can
start at $w(x)+1$. Indeed $63+2+5=70\le71$ at entry, and the change
in combined cost is at most $1+w(x)-x\le w(x)$. This gives at least
$w^{(n)}(1)$ terms for $n>0$. One may next use the entire one-side
construction with the enlarged budget and then the final common game.

Another option begins with $H=T_2$ and $A$ running from budget 63,
giving $w(62)$ moves. Afterwards restrict $H$ to terms of $S$ avoiding
$T_2$. The [existing seed](TreeThree/SafeSeed.lean) already belongs to
this smaller family. The gain depends on which start is chosen.

## Small tests

A local Python run used [the unordered-tree enumerator and matching
test](tools/after_d.py). In each orientation it checked the proposed
66 preliminary moves for size, legality, exclusion of the played fourth
move and occurrence of the opposite one. It checked all one-side
images through side order 7, consisting of 661 common trees and 85
all-green trees, and 384 two-side images with combined side order
at most 7. All 556,516 ordered one-side pairs and 147,456 ordered
two-side pairs per orientation had exactly the predicted comparisons.
The preliminary moves did not enter either class, and no two-side
image entered a one-side image.

As a separate small check, depth-first enumeration of colour-preserving
vertex injections, testing each meet as soon as both vertices were
assigned, agreed with the matching routine on 3,528 ordered pairs
across both orientations through combined side order 4. These finite
checks do not certify the general two-side replay.
