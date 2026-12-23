# Later choices after the fork or the chain

**Status.** Lean has verified [the forced fifth choice and a stronger delay theorem](Fifth.md), using a version of the layered code below with variable width and no artificial roots. Lean now verifies the [sixth move](SixClass.md) and [the forced blue leaves on turn seven](Seven.md) using different replays. The proposed general exchanges below remain paper arguments. See also the [alternative preliminary sequence](T5Ideas.md).
The [binary comparison](TreeThree/DBin.lean) checks a related, simpler
one-level construction. A proposed exchange of arbitrary tag counts fails
at a specific step described below. Equality of the two games is open.

## Notation and proposed conclusions

Work after D, with either fourth move from [AfterD](AfterD.md).
Write $T_j$ for a zero carrying $j$ greens, a chain after $F=01(1,1)$
or a star after $L=0111$. Thus $T_0=0$, $T_1=01$, $T_2=011$,
and $T_3$ is the other fourth move. Every tree must contain a zero.
All trees are unordered. Write $G(A,B,...)$ for a green root,
$U^k(A)$ for $k$ unary green ancestors, $P_j$ for a pure green chain
of size $j$, and a superscript on a child within a list for multiplicity.

The proposed conclusions in either game are the following.

1. Every optimal continuation starts at turns 5 and 6 with $T_4$ and
   $U^2(T_3)$. All later $T_3$ tags are at depth zero or one.
2. An optimum can put every move containing $T_3$ before all moves
   without $T_3$. Call these classes marked and low from now on.
3. Within the marked segment, an optimum can put the complex moves
   before the simpler ones, defined below. The surviving complexity is
   a game of multisets of low side arms. The two games differ on some
   comparisons with surplus tags.

We give the arguments for scrutiny. There is no priority claim.

## The common long prefix

All of the following plays are marked. Start with $T_4,U^2(T_3)$.
At turns 7, 8 and 9 play respectively

$$
 G(T_3,T_1),\quad G(T_3,P_3),\quad G(T_3,P_2,P_2).
$$

These have orders 7, 8 and 9. From turn 10 play
$G(T_3,P_2^k,0^b,1^c)$. Start at $k=1,b=3$. At entry turn $t$ to
a block set $c=t-5-2k-b$ and descend to zero. Then decrease $b$ by
one. After $k=1,b=0$ reset to $k=0,b=31$.

For $k=1$ the entry turns are $10,11,14,21$, with initial
$c=0,2,6,14$. The next turn is 36. For $k=0$ the first block again
has $c=0$. If one block starts with $c=x$, the next starts at $2x+2$.
There are 32 such blocks. The last alone has length $2^{32}-1$.
All sizes equal the entry turn initially and then decrease.

The first move needs a larger tag than any later move provides.
The second requires two ancestors of its tag. In every remaining
comparison the unique large tag forces the roots and occupies that arm.
The next three tests successively require a nonterminal zero on the side,
a three-green chain there, and two distinct two-green arms. Later
comparisons require nondecreasing $k$, and at equal $k$ all those arms
are occupied, forcing nondecreasing $b$ and $c$. This verifies the
prefix, including both kinds of payload. No prefix tree enters a low tree.

## Layered coding of a missing pattern

Suppose a green-rooted move $X$ of size at most 6, all of whose tags
have size at most $T_2$, is played at turn 5 or 6. We describe a linear
comparison-reflecting map from all subsequent trees to low trees.
This part applies to arbitrary green payloads in the input.
The deliberately loose constants also work at size 7.

Put $r=6$. Let $R_1$ mean containing a zero carrying at least two
green vertices. Let $R_{j+1}$ mean containing a green vertex with
at least $r$ child branches satisfying $R_j$. Each test is inherited
upwards. A tree satisfying $R_1$ supplies any required tag up to $T_2$
as well as a green leaf. If a pattern has at most $j$ outer green
vertices on a path and degree at most $r$ there, then $R_{j+1}$
suffices to realize it. Induct on $j$, using distinct branches of the
witnessing green vertex for the child patterns. In particular a tree
avoiding $X$ fails $R_7$.

Use markers $V_1=T_2$ and $V_{j+1}=G(V_j^{r+2})$.
At level $j$ the input fails $R_{j+1}$. Prepend one artificial green
root whenever starting a level, including on a lower-level recursive
call. This does not introduce a forbidden rank, since $r>1$.

* At a level-1 green vertex, recursively code its $R_1$ children at
  the same level. Leave other children unchanged. Fill to exactly
  $r$ arms containing $V_1$ by adding copies of $U(V_1)$.
  Replace a reached zero, necessarily carrying a payload $A$,
  with $G(V_1^{r+1},A)$, leaving $A$ unchanged.
* At a higher level $j$, code the $R_j$ children at that same level.
  Give every other child the entire level-$(j-1)$ code. Fill to exactly
  $r$ arms containing $V_j$ with copies of $V_j$. All reached original
  vertices at this level are green. A zero has only green descendants
  and cannot satisfy $R_2$.

There is at least one filler at every processed green vertex since
$r$ active children would force the next rank. Each real recursive code
contains its marker and is too large to enter a filler. At level 1 this
last point also follows from the branching root. Lower-level outputs
avoid the marker of the next level. Indeed no vertex has $r+2$ arms
containing the current marker. This holds in unchanged children,
markers and fillers, as well as at processed roots. The output contains
a zero and every payload has at most two greens.

To check reflection, consider an aligned root match. All arms containing
the current marker require distinct such arms in the target. At level 1
the $r+1$ case cannot enter the $r$ case. Conversely an $r$ case
has an arm containing $U(V_1)$, impossible among the $r+1$ short
markers and the green payload. Thus the original root types agree.
The active arms are saturated. Inactive arms must match inactive arms,
and real recursive arms cannot enter fillers. Recover the comparison
by induction, using the lower-level assertion for inactive arms.
A dive must enter a real active arm, giving the same dive in the input.
Induction on target subtree size handles these dives within a level.
Finally $U(S)$ entering $U(T)$ implies $S$ enters $T$, whether roots
align or the source dives. This removes each pair of artificial roots.

The marker sizes through level 6 are $3,25,201,1609,12873,102985$.
A processed vertex contributes at most $1+6\cdot102985$ vertices
beyond its child data, with the level-1 rules cheaper. Each original
vertex is processed or retained once. At most six artificial roots
per original vertex are charged to the root of the corresponding input.
Thus $q=5{,}000{,}000$ suffices for a cost of $qn$ on order $n$.

Use the long prefix instead of the original start. Replay each old
term by $q$ copies with $q-1,\ldots,0$ unary green ancestors. A code
has a branching root so it cannot align with a unary padding vertex.
Within a block order decreases in size. If the old suffix starts at
turn $a\le8$, the first new block fits by $q(a+1)$, far below
$2^{31}$, and later blocks grow by exactly $q$ turns. This strictly
beats a play beginning with the specified exclusion.

## The larger-tag exceptions at turns 5 and 6

An initial undersized move at either turn could be preceded by its
unary green extension. This preserves the earlier tag bound and the
suffix by transitivity. Hence only full-size moves need examination.

At turn 5 the only green-rooted exception is $G(T_3)$. After it every
green-rooted tree $A$ is low. Instead play $T_4$, then
$G(T_3,1),G(T_3,0,0),G(T_3,0)$ through turn 8.
Replace green-rooted $A$ by $G(0,A)$ and a pure zero-rooted term
of size $n$ by $U^{n-1}(T_3)$. Costs increase by two and three
respectively. The former have two or more zeros and no large tag.
The latter have one large tag and no sibling of its ancestor path.
The prefix is avoided. In a green case the old green root cannot land
on a dummy zero. In a pure case size reflects the original order.
Thus the three extra turns give a strict improvement.

Once $T_4$ has been played the only turns of size 6 with large tags are
$U^2(T_3),G(T_3,0),G(T_3,1)$. The short arguments below rule out
the last two. Each alternative prefix begins with $T_4,U^2(T_3)$.

* After $G(T_3,0)$ every marked tree has only one zero. Replace each
  by $G(T_3,H)$ where $H$ is the old tree with its tag shortened
  to $T_0$. Replace low $A$ by $G(0,0,A)$. The extra costs are
  two and three. At turns 7–9 play
  $G(T_3,0,0),G(T_3,T_1),G(T_3,G(0,0))$.
  None enters a code. The first needs two side arms, and $H$ has
  just one terminal zero, excluding each of the other side tests.
  The two code classes separate by zero count and the large tag.
* After $G(T_3,1)$ any marked tree consists of one large tag under a
  unary green spine with only bare zero leaves as side branches.
  Use $G(T_3,H)$ with the original large tag shortened to $T_1$.
  Now $H$ avoids both $T_2$ and $G(1,1)$. Replace low $A$ by
  $G(T_2,T_2,A)$. The extra costs are three and seven.
  At turn 7 play $G(T_3,0,0)$. At turns 8–13 use $G(T_3,Z)$
  with $Z$ successively
  $T_2,G(1,1,1),G(1,1,0,0),G(1,1,0),G(P_2,1),G(1,1)$.
  The orders are $8,9,10,9,9,8$. After $T_2$ the side arms
  have only bare zeros. The three-green fork test fails in all
  subsequent sides, then the number of zero leaves decreases, and
  the two-green chain in one arm is lost. Each side test is absent
  from $H$. The codes separate by a large tag in one direction and
  two distinct $T_2$ occurrences in the other.

In both cases a comparison between marked codes forces root alignment
and pairs their $H$ arms. The distinguished shortened tag is unique
and must match, so its old payload can be restored. Among low codes a
dive immediately gives the old comparison by composition. At an aligned
root identical dummy arms cancel. If $A$ enters one of them, some
dummy must enter the target data arm, giving the same conclusion.

## Exchange of marked and low moves

After $U^2(T_3)$ the marked moves are the pure $T_3$ and
$G(T_3^k,B)$ with $k\ge1$ and $B$ a finite multiset of low children.
Suppose the first low move $p$ is played at $h\ge7$. It has size $h$
by the unary extension argument. Every subsequent low tree and every
arm of $B$ in a later marked tree avoids $p$.

If some later marked tree exceeds $h$, prune it one leaf at a time
while retaining one $T_3$. After reaching $G(T_3)$ remove the root.
Play the prunings of sizes $h,h-1,\ldots,4$ before $p$, reaching
$2h-3$. All are marked, available by transitivity, and retain the
depth bound. Follow them with $U^2(G(p,1))$ and $U^2(G(p,0))$,
each of size $h+4$. At $t=2h-1$ begin the blocks
$U(G(p,0^b,1^c))$ for $b=4,3,\ldots,0$. Reset $c=t-h-2-b$
at each block and run down to zero, omitting the final empty sibling
case. At $h=7$ the initial values are $0,2,6,14,30$.
In general the first is $h-7$ and the recurrence is $x\mapsto2x+2$,
so these reach at least $4h+3$.

These low moves all require a proper descendant fork having $p$ in
one arm. That fork is pinned in any match between them, since $p$
itself is too small to host the fork with its arms. Hence the two
extra ancestors prevent the first two terms entering the block terms.
Within the blocks the $p$ arm is forced and leaf counts compare.

Skip the old $p$ and replay everything after it as follows.

| Old term | New term |
|---|---|
| Low $A$ | $G(p,p,p,A)$ |
| $G(T_3^k,B)$ | $G(p,U^{k+1}(p),B)$ |
| Pure $T_3$ | $G(p,U(p))$ |

All terms here are low. No proper descendant fork hosts an arm
containing $p$, so no preliminary low move enters. Every comparison
must align roots, since source codes have two disjoint copies of $p$
and target children have at most one. Low to marked would require three
such arms. Marked to low would need $U(p)$ in a single arm.
Within classes the $p$ arms are occupied. The longer arm compares
$k$ by size, leaving the original side arms to compare. The pure tag
corresponds to $k=0$ and enters every marked tree.
Costs increase by at most $3h+2$. This beats the old play.

Consequently all later marked terms in an optimum are already
affordable at the first low turn. Move them forward in order.
No marked term enters a low one. If there was no low move the
conclusion already holds. This proves the proposed exchange.

## Exchange inside the marked segment

Call a marked move **simple** if it is $T_3$, $G(T_3)$ or
$G(T_3,X)$ for a single low side tree $X$. All others are complex.
After separating marked plays, each additional marked turn strictly
helps, since the low suffix can be kept unchanged and shifted later.

Let $h$ be the first simple turn. The first two simple shapes admit
no subsequent complex move. Otherwise $p=G(T_3,X)$ with
$x=|X|=h-5$, since extending $X$ preserves simplicity and no earlier
complex move can enter it. Every individual low side arm $B_i$ of
a later marked term avoids $X$.

For $h\ge10$, suppose a later complex term is larger than $h$.
It has at least two arms besides one retained $T_3$, since the
only other complex possibility $G(T_3,T_3)$ has size 9.
Retain two such arms down to single leaves, pruning all other
unneeded vertices. This gives available complex moves of all sizes
$h$ down to 7, funding $h-6$ turns. At turn $2h-6$ insert three
simple moves $G(T_3,Y)$ with the following successive sides

$$
 U^2(G(X,0)),\qquad U^2(G(X,1)),\qquad U(G(X,0)).
$$

Their sizes are $h+4,h+4,h+3$, which fit since $h\ge10$.
The fork carrying $X$ is pinned by size. Its two leaf choices
are incompatible, and the last fork has only one ancestor in its side.
Now skip $p$. Keep pure $T_3$ unchanged. Replay each subsequent
green-rooted marked move as

$$
 G(T_3^k,B)\longmapsto G(T_3,G(U^{k-1}(X),B)).
$$

The new tree is simple, so all previous complex terms are excluded.
The size increase is $x+4-3k\le h-4$, exactly affordable from turn
$2h-3$. None of the three temporary sides enters a replay side. They
require a proper descendant fork having $X$ in one arm, whereas in
a replay side every proper subtree containing $X$ is unary above $X$.
A match
forces alignment of the large tags, leaving the inner green roots to
compare. Aligned inner roots must use the $X$ arm for the $X$ arm,
recovering $k$ and the side comparison. A dive cannot enter a target
$B_i$. To enter the unary arm it must land above its copy of $X$ by
size. Thus the source has no other arms and $k$ is still bounded by
the target count. This proves reflection and gives strictly more turns.

For $7\le h\le9$ replace the whole marked start by the following
complex moves, each written as the side forest following a single
$T_3$.

| Turn | Side forest |
|---|---|
| 7 | $0,0$ |
| 8 | $0,P_2$ |
| 9 | $0,1,1,1$ |
| 10 | $0,1,1$ |
| 11 | $0,1$ |
| 12 | $P_2,P_2,P_2$ |
| 13 | $P_2,P_2,1,1,1$ |
| 14 | $P_2,P_2,1,1$ |

The tag is forced. The second move needs an extended green arm as
well as a zero. After turns 9–11 the zero disappears, then the number
of two-vertex arms decreases, then the leaf count decreases.
All sizes fit. Starting at turn 15 the same replay fits even for
$h=9$, since the largest required size on the first replay turn
is $h+1+(h-4)=15$ at $h=9$. This improves on the assumed early singleton.
Thus a longest marked segment can be sorted with complex plays first.

## A failed stronger exchange and the remaining question

A tempting generalization takes the first $G(T_3^m,P)$ among moves
with at least $m$ tags, and proposes $G(P)$ as a marker absent in all
later side arms. **This implication fails for multiset $P$.** For
example $G(T_3,0,0)$ does not enter $G(T_3,G(0,0))$ despite the
sole side arm being exactly $G(0,0)$. The earlier two zero arms must
have distinct images at the global root. The singleton exchange avoids
this mistake by testing one side tree instead of an entire multiset.

The complex phase starts at turn 7. A full-size complex choice then
has two leaf sides, so it is $G(T_3,0,0)$, $G(T_3,0,1)$ or
$G(T_3,1,1)$. Each prevents three large tags. In the two-tag layer
the first choice leaves only all-green sides, the second leaves no
sides, and the third leaves only bare zero leaves. Equal-tag
comparisons are independent of the payload shape. With a spare
tag the problem remains. A pure $P_3$ or $G(1,1)$ arm can enter the
spare tag in one model but not the other.

One possible repair is to track the partial matching of the earlier
side multiset to individual later arms. A maximum matching failing
to cover all earlier sides gives a deficient subset. Only a bounded
number of later arms can receive any member of that subset. A code
would still have to preserve those exceptional arms, their distinctness
and the turn budget. Another route is to isolate the first all-green
side move after $G(T_3,0,0)$. A one-tag source with any zero on a side
must use the spare tag in a two-tag target and then cannot suffer the
green-arm discrepancy. Neither repair is proved here.
