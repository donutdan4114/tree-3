# The first two choices after the stars

**Finite calculation, 24 December 2026 UTC.** [The six-row theorem](TreeThree/SixList.lean) rules out 51 of the 57 rows below. See [the new table](#counting-and-identifying-the-short-list) for the resulting six possibilities. We retain the original set for reproducibility. The lower estimate over a superset remains valid. The [first move](StarOpening.md) and [high-arm condition](TreeThree/StarHigh.lean) are Lean theorems for the actual uncapped Three game. The enumeration below uses those theorems. It has no Lean certificate. A candidate means only that it passes the stated necessary tests.

Let $t=3m+2$ with $m=2^{48}-1$, $A=S_m$, $E=S_{m+1}$ and $X=(A,E,E)$. Stars here count vertices. At costs $t+1,t+2$ the second and third moves $Y,Z$ use the full allowances by [Second.threeCosts](TreeThree/SecondThird.lean). Each arm contains $A$ by [StarHigh.high](TreeThree/StarHigh.lean). From $(A,A,A)$ these moves can therefore be reached by adding just three or four vertices respectively.

A one-vertex growth adds a leaf or a unary vertex, including above the old root. For completeness, identify the earlier tree with its meet-closed image. If any target vertex lies outside the paths joining that image, a leaf can be pruned there or a unary root dropped above the image. Otherwise an extra vertex on the joining paths cannot branch, since it would be the meet of two image vertices. Contract a unary vertex in that case. Repeating recovers the source. Apply this argument on matched arms independently.

## A finite list at the actual input

[after_stars.py](tools/after_stars.py) uses [compressed.py](tools/compressed.py) to store a child type with its multiplicity. It computes at $m$ itself. Siblings and the three arms are unordered. Write $U$ for adding one unary parent.

| Extra vertices on the arms of $Y$ | Candidates after excluding extensions of $X$ |
|---|---:|
| 0, 0, 3 | 26 |
| 0, 1, 2 | 24 |
| 1, 1, 1 | 7 |

The three-step expansion gives 63 shapes, of which six are excluded. At the next cost there are 253 shapes with all arms high. Exactly 30 already contain $X$. All shapes with a low arm at that cost are compulsory by [StarHigh.forced](TreeThree/StarHigh.lean). Among the remaining 223 high shapes, the additional omissions are the one-vertex extensions of $Y$ outside the cone of $X$. The 57 resulting sets are distinct and have between 4 and 14 members. Each of the 223 shapes occurs in one to four of those sets. This fixes a finite set of questions about the next layer. It gives no method of answering all of them.

## A loss bound independent of the frozen games

For each $Y$, let $Z$ run over those of the 223 shapes still available. There are 12,156 pairs in this test. Write $D$ for one step of extension. After $X,Y,Z$, every surviving eligible shape through $t+3$ is immediately affordable. It must occur in the optimum by [insertion](TreeThree/Insertion.lean). Thus the total number of omissions through this cost is

$$|D(X)| + |D^2(X)\cup D(Y)| + |D^3(X)\cup D^2(Y)\cup D(Z)|.$$

The computed range over the pairs is 201 to 305. The minimum splits as $6+34+161$ and requires three copies of $U(A)$ on move two. The two third moves attaining that finite minimum are $(A,A,S_{m+4})$ and $(U(A),U(A),S_{m+2})$. This agrees with the constrained cases in [Lookahead](Lookahead.md) and excludes its proposed overall loss of 199 for a longest **uncapped** play. No conclusion that either minimizing pair attains a longest uncapped play follows.

Run `python3 -B tools/after_stars.py` from the project root. [Searches and limitations](PRIOR_ART.md#after-the-stars).

## Questions about the 57 formal rows

**Separate finite problem.** These numbers refer to all 57 rows of the first calculation, including the 44 now excluded by [the thirteen-entry bound](Thirteen.md). They measure how much information the immediate extensions carry. The lower bounds on query counts do not apply to the smaller set or to actual optima.

Assume an unknown row is selected from the 57. Each question is whether one of the 223 individual shapes at cost $t+2$ is omitted. The positive rows for this question are those covered by the shape. This follows from the [omission criterion](Second.md) with the first move fixed. There are 16 questions positive on one row, 91 on two, 107 on three and 9 on four. There are 222 distinct positive sets.

**Recognizing a proposed row.** Fifteen rows have a singleton question. Every row can be isolated by the intersection of two positive sets. No negative answer isolates a row since it leaves at least 53 possibilities. The maximum number of positive examples required to specify a row is therefore two.

**Identifying an unknown row adaptively.** The minimum possible worst-case depth is 21. [The checker](tools/star_queries.py) gives twenty disjoint positive sets covering 55 rows, asked in the listed order. A first positive answer on question $i$ with $s$ rows left needs at most $s-1$ more questions since the row signatures are distinct. In each case $i+s-1\le21$. With no positive answer, the two remaining rows take one question.

For the reverse inequality, follow the negative branch. Trim each successive positive set to the rows it newly covers. Among 19 questions, let $j$ of these disjoint sets have size four. At most two can. After reserving them, the maximum numbers of disjoint three-subsets of positive sets are $16,14,11$ for $j=0,1,2$. The checker enumerates the choices of four-sets and solves the remaining packing problem by searching cliques in the disjointness graph. A greedy colouring gives a valid upper bound at each search node. Thus at most $38+2j+(16,14,11)_j\le54$ rows can be covered. At least three survive and one further question cannot finish.

**Questions fixed in advance.** At least 27 are needed. With $q$ questions, sum the number of positive answers in each row, truncating each count at two. Distinct signatures permit at most one zero and $q$ singletons, giving sum at least $112-q$. Enumerating subsets of the nine four-sets gives maximum truncated sums $0,4,8,12,16,20,22,24,24,24$ in order of subset size $j$. Each is at most $3j+5$. The other questions add at most three each. Thus $112-q\le3q+5$. Attainment is open.

Run the checker with Python 3.10 or newer, using the command `python3 -B tools/star_queries.py` at the project root. It builds incidence both by growing a row and by pruning a question. The certificate numbers rows by canonical shape, independent of interning order. None of these checks supplies an actual answer in an optimum. [Prior work on teaching and identification](PRIOR_ART.md#questions-on-the-formal-rows).

## Applying both delays to both moves

**Further finite calculation, 24 December 2026 UTC.** The [two delays](Thirteen.md) apply on move three as well. For each of the 57 second and 223 third rows, test the following conditions in addition to the earlier tests.

* At least two arms exceed $m$ vertices by [StarDelay.two](TreeThree/StarDelay.lean).
* If any arm is $A$, there must be an upper arm strictly larger than $E$. Indeed, otherwise the two other arms both avoid $E$ or one equals $E$ and the other avoids $E$. Either possibility violates [MiddleDelay.early](TreeThree/MiddleDelay.lean). There cannot be two upper arms since $AEE$ is excluded. An arm is upper exactly when a vertex anywhere has at least $m$ children.

These checks leave 13 second rows and 75 third rows. The latter split into 39 with surpluses $(1,1,2)$ and 18 each with $(0,1,3)$ and $(0,2,2)$. Exclude pairs in which the second embeds into the third. The result is 868 pairs. The computed loss range over this smaller set is **201 to 264**. Of the two previous minimizers, $(A,A,S_{m+4})$ cannot occur on move three because it has two minimum arms. Only

$$Y=(U(A),U(A),U(A)),\qquad Z=(U(A),U(A),S_{m+2})$$

remains at 201. Thus if a longest uncapped play realizes 201, this pair is necessary. [The unary cube delay](CubeDelay.md) now excludes this last pair as well. The numerical range and uniqueness in the table are Python results. [Review and search record](PRIOR_ART.md#the-reduced-loss-table).

## Counting and identifying the short list

**Finite check at the actual input, 24 December 2026 UTC.** In this section use the arm names of [SecondStar](SecondStar.md). Here $X$ is the unary extension of $A$, $Y$ extends one leaf of $A$, and $Z$ is the star on $m+2$ vertices. This differs from the triple variables in the earlier sections. The game is uncapped, with a moving root, unordered arms and the same one-vertex increase per turn. All tests below concern **formal candidates**, including any rows that turn out to be impossible in an optimal play.

[short_list.py](tools/short_list.py) starts with the [seven rows](SecondUpper.md) and the same 75 third rows as before. The first data column counts all omissions at cost $t+2$, including the 30 forced by $AEE$. The second counts compatible third rows. Each of the final two columns sums the omissions at costs $t+1,t+2,t+3$, taking the minimum or maximum over those third rows. The new tests concern the second move. A third move has higher cost and cannot embed into any cost-$t+1$ target.

| Second triple | Missing at $t+2$ | Compatible thirds | Least loss | Greatest loss |
|---|---:|---:|---:|---:|
| $X^3$ | 34 | 71 | 201 | 211 |
| $Y^3$ | 35 | 70 | 211 | 220 |
| $EX^2$ | 36 | 69 | 216 | 224 |
| $EXY$ | 40 | 65 | 248 | 256 |
| $EY^2$ | 37 | 68 | 225 | 234 |
| $AZX$ | 38 | 67 | 226 | 235 |
| $AZY$ | 39 | 66 | 232 | 242 |

The seven numbers in the first column are distinct and consecutive. Thus even the **number** missing at $t+2$ identifies the second move if we know it is among these rows. This table alone does not select a row. Removing $X^3$ eliminates every pair attaining 201. Of the 405 pairs left from 476, the only pairs attaining 211 start with $Y^3$ and continue with $ZX^2$ or $ZY^2$. Both have losses $6,35,170$. The [third triple theorem](ThirdStar.md) now selects the latter pair, so 211 applies to every longest play.

### Three fixed questions on six rows

**Lean result for the six rows.** In an uncapped optimum at the actual start, ask which of the following cost-$t+2$ triples are absent throughout the block, up to mutual embedding. Each answer is 1 for absent and 0 for present.

$$ZXY,\quad EXU(Y),\quad ZY^2.$$

| Second triple | $ZXY$ absent | $EXU(Y)$ absent | $ZY^2$ absent |
|---|---:|---:|---:|
| $Y^3$ | 0 | 0 | 0 |
| $EX^2$ | 0 | 1 | 0 |
| $EXY$ | 1 | 1 | 0 |
| $EY^2$ | 0 | 0 | 1 |
| $AZX$ | 1 | 0 | 0 |
| $AZY$ | 1 | 0 | 1 |

The first move $AE^2$ misses all three questions. By [Second.selected](TreeThree/SecondShadow.lean), absence therefore says exactly that the second move embeds into the question. [SixCompare](TreeThree/SixCompare.lean) checks the 25 comparisons between possible input and target arms. For example, both $X$ and $Y$ enter $U(Y)$, while $E$ does not. [SixTable](TreeThree/SixTable.lean) tests all injective assignments of the three arms and proves the six answer rows are distinct. [SixTests.response and recover](TreeThree/SixTests.lean) prove both directions of the table. In particular the strings 011 and 111 are impossible. Any two longest plays with the same three answers agree on the second triple up to shape. A [further theorem](TwoRows.md) now forces 0 on the first two questions, leaving 000 and 001. [JointForce.answers](TreeThree/JointSecond.lean) now forces 000 in every optimum.

**Further finite observations.** Two binary answers have only four outcomes, so three are necessary if every formal row must be distinguished. Every row also has at least one extension with a positive answer only on that row, so testing a **given** row takes just one carefully chosen question. The program verifies the incidence both by growing rows and by pruning questions.

With $X^3$ added back, the first and second rows both give $000$. A fourth fixed question about $X^2 U(X)$ separates them. Three fixed questions would need seven distinct three-bit strings, forcing at least three positive answers in each column. Only $ZXY$ can give three positives, and no question can give more. Questions outside the additional omissions have the same answer for every row and cannot help.

Three **adaptive** questions suffice even on all seven rows. First ask about $ZXY$. A positive answer leaves $EXY,AZX,AZY$, which two private questions separate. A negative answer leaves $X^3,Y^3,EX^2,EY^2$. Ask about $Y^2G(P_2)$, where $G(P_2)$ extends one leaf of $E$. A positive answer leaves $Y^3,EY^2$, and a negative one leaves $X^3,EX^2$. Use a private question within the remaining pair. The lower bound again follows from the number of outcomes. None of these information bounds proves that every row occurs in a longest history.

[Review, limitations and prior work](PRIOR_ART.md#counts-on-the-short-list).
