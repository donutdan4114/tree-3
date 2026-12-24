# The exact value of weak tree(3)

**Lean proves that 844,424,930,131,960 moves are possible and that every legal play ends within that many moves.** This is the unlabelled, unordered, rooted game with a moving root. Move $i$ has allowance $i+3$, starting at $i=1$. The [five-page note](paper/weak-tree.pdf) gives a short overview. [CheckWeak.lean](CheckWeak.lean) spells out the claim without referring to a maximum function.

## Prior work

[Giroux's Conjecture 10](https://arxiv.org/pdf/2601.19658#page=7) proposed this equality. [Dstty's 22 November 2026 release](https://github.com/Dstty/weak-tree3/blob/v2.0.0/lean/OpeningProgress.lean) already gives a complete Lean proof. See also the [6 December note and Python check](https://tree3-bounds.ryansim92.chatgpt.site/other-results/#weak-tree-three) and [another formal upper bound](https://github.com/bartoszkalinczuk/weak_tree_upper_bound/blob/982b728c97e84ca0869131f28390fb7d18c015f2/proofs/paper/tree3.tex). Our [Lean proof](CheckWeak.lean) verifies [attainment](TreeThree/GreenStem.lean) and [maximality](TreeThree/WeakExact.lean) without native evaluation. The application to the uppercase game is a separate statement. See the [source review](PRIOR_ART.md#other-formalizations) and [address-tree translation](address/Bridge.lean).

## Abstract

We obtain the matching upper bound for the lower bound of [Giroux, Theorem 8](https://arxiv.org/pdf/2601.19658#page=2), so
$$
\mathrm{tree}(3)=844\,424\,930\,131\,960=3\cdot 2^{48}-8.
$$

The [Lean construction](TreeThree/GreenStem.lean) attains it. [Twelve.weakFirst](TreeThree/Twelve.lean) bounds every play beginning without the three-leaf star by 196,604 moves. This leaves only binary trees after the star. We split the binary continuations by the next one or two moves. For the cases reaching the bound, a reflection of arm lengths controls arbitrary interleavings with paths. Small recurrences then reduce the required counts to the [sorted-pair theorem](TreeThree/SortedPairs.lean). Three different prefixes admit the same long continuation.

The number under investigation is **lowercase** $\mathrm{tree}(3)$. By [Eleven.optimal](TreeThree/ElevenFinal.lean) it is the length of one consecutive block in every longest game for **uppercase** $\mathrm{TREE}(3)$. [WeakBlock.jump](TreeThree/WeakBlock.lean) places the last turn of this block at 844,424,930,131,971 and proves its size and that of the following tree. The total length of the uppercase game remains open. Independent review and priority checks are incomplete.

## Guide for reviewers

The sharp cases begin with a two-fork tree on turn five or a stem of length two on turn five followed by one of two specific trees on turn six. Check the [two-layer recurrence and its three-layer extension](#a-finite-calculation-for-the-required-stem-budgets), the [path argument](#paths-can-be-charged-sharply) and the [two stem cases](#a-two-vertex-stem-above-a-cherry) first. In particular, deleting one kind of move without increasing the allowance can invalidate the next move. Each deletion below either prepays a bound on the whole deleted class or uses a separate argument for interleaving.

### How the Lean proof relates to this account

The main result is [WeakExact.maximum](TreeThree/WeakExact.lean). The [indexed version](TreeThree/WeakIndexed.lean) proves the same two claims using just finite rooted orders. [WeakExact.reduce](TreeThree/WeakExactBridge.lean) transfers every star continuation to binary trees. [WeakTree](TreeThree/WeakTree.lean) covers undersized moves by embeddings into the listed representatives. The details below give a companion argument. Some auxiliary estimates differ from the formal proof.

| Step | Choice made in Lean |
| --- | --- |
| Count without changing the budget accidentally | [WeakCount](TreeThree/WeakCount.lean) charges whole finite classes before deleting them. [WeakRoot](TreeThree/WeakRoot.lean) and [WeakLayers](TreeThree/WeakLayers.lean) verify the recurrences used at the sharp budgets. |
| Bound the stem game | [WeakStem.sharp](TreeThree/WeakStem.lean) gives an exact maximum at normalized allowance three. [The capped proof](TreeThree/WeakStemThree.lean) handles allowance four and three layers. Several losing cases use coarser plane and line estimates. No general sorted-triple formula is assumed. |
| Mix paths and forks | [WeakPathsCharge](TreeThree/WeakPathsCharge.lean) constructs two separate sets of affordable partners for actual later nonpaths. See [one fork](TreeThree/WeakPathsOne.lean), [the diagonal exception](TreeThree/WeakPathsThree.lean) and [the extra line](TreeThree/WeakPaths.lean). |
| Short paths and small forks | [WeakShortPath](TreeThree/WeakShortPath.lean) uses two ordered child slots, giving bounds 677 and 458,330. [WeakForkStrip](TreeThree/WeakForkStrip.lean) allows 25 groups. [WeakFork](TreeThree/WeakFork.lean) uses 32 groups for a common forbidden fork after the tall stem. |
| Combs | [One fork](TreeThree/WeakCombOne.lean) allows 17 groups. [Two forks](TreeThree/WeakCombTwo.lean) gives the first lower fork count by allowance 20 if it occurs, then allows 39 groups. |
| Child forks and pairs | [WeakChild](TreeThree/WeakChild.lean) groups unary trees with path-and-child lines. [WeakQS](TreeThree/WeakQS.lean) uses one three-class calculation for two openings, including unary trees in the zero row. |

## Conventions and counting rules

The turn number is the size budget. The first turn is 4. An endpoint is the **next free turn**, so subtract 4 for the total length. An embedding is injective and preserves binary meets, with no requirement that roots coincide. Call a vertex a fork when it has two children. The initial star excludes every later vertex of degree at least three in the downward direction. Thus all subsequent trees are binary, allowing unary vertices.

Write $P_j$ for a path of $j\ge1$ vertices and $U(X)$ for a unary parent above $X$. Write $[X,Y]$ for a new root with children $X,Y$, and $K(i,j)=[P_i,P_j]$ for $1\le i\le j$. Put $C=K(1,1)$ and $J_a=U^a(C)$. Heights count vertices. A path embeds exactly when its size is at most the target height. A fork embeds by sending its arms into separate child branches of some target vertex. This gives the usual recursive embedding test by descending into one branch or matching at the root.

Use the functions
$$
\Delta(d)=d(d+1)/2,\qquad F(v)=(6+2(v\bmod 2))2^{\lfloor v/2\rfloor}-4.
$$

For sorted pairs $0\le b\le c$ of cost $b+c$ with initial allowance $d$, [the sorted-pair lemma](SortedPair.md#1-sorted-pairs) gives the exact shifted endpoint $d+1+\text{length}=F(d)$. When the tree cost is three plus the normalized cost, the ordinary endpoint is two more than this shifted endpoint. The only larger stem games required here can be bounded by small finite recursions.

A power of a function denotes iteration. Define
$$
N=F^3(2)+2=422\,212\,465\,065\,982.
$$
Indeed $F(2)=8$ and $F(8)=92$. The endpoint to prove is $2N=F(94)$.

### Lines and sorted pairs

Throughout, separate classes can be granted independence for upper bounds. Removing at most $k$ terms and starting the other terms $k$ turns later preserves legality. A line has a nonnegative parameter and comparison by ordinary order. If its first term appears at $s$ and the cost is at least $c$ plus the parameter, then at most $s-c+1$ terms of that line occur in all. A collection of $l$ independent lines of cost at least one plus the parameter starting at $s$ therefore has endpoint at most $s2^l$. Charge all terms of the first line visited, then repeat. In an unsorted or sorted pair a first move $(i,j)$ restricts subsequent terms to at most $i+j$ lines, by recording the first deficient coordinate and its value.

The root forks $K(i,j)$ together with paths have an exact description by sorted nonnegative pairs. Use $(0,j)$ for $P_{j+1}$. In both cases cost is $1+i+j$ and comparison is coordinatewise, so the endpoint from turn $s$ is $F(s-1)$. Call this class $R$.

For $R$ and extra independent lines with minimum costs listed in the multiset $L$, define an upper bound $B(s,L)$. Use $B(s,\varnothing)=F(s-1)$. Otherwise take the largest of the following integers.

* For each $c\in L$ with $c\le s$, include $B(2s-c+1,L\setminus\{c\})$, deleting one occurrence.
* For each $0\le x\le \lfloor(s-1)/2\rfloor$, put $d=s-1-2x$ and include
  $$
  (s+1+\Delta(d))\,2^{x+|L|}.
  $$

The first alternative charges every term of the extra line played first. For the second, if the first move in the whole game is a root pair $(x,y)$, the remaining pairs either start below $x$ or have both coordinates in $[x,y)$. There are at most $x$ lines and $\Delta(d)$ individual points. Charge the points and the initial term, then bound all lines together. These arguments allow every interleaving. The following table evaluates the recursion used below.

| $s$ | $L$ | $B(s,L)$ |
|---|---|---:|
| 12 | 5,5 | 1,048,572 |
| 8 | 4,4 | 12,284 |
| 14 | 4,4,4 | 211,106,232,532,988 |
| 9 | 4,5,6,7 | 70,368,744,177,660 |
| 13 | 5,5 | 4,194,300 |
| 11 | 5,5,5 | 4,294,967,292 |
| 23 | 5,5 | 4,398,046,511,100 |

### A finite calculation for the required stem budgets

Here we work with nonnegative coordinates $(a,b,c)$ and $b\le c$, ordered coordinatewise. Normalize the cost to $a+b+c$, starting at $d$. This section measures the shifted endpoint $d+1+\text{length}$. Thus a line with nonnegative parameter and no other cost at most doubles the current shifted endpoint. For a root pair $(b,c)$ in layer $a=0$ together with extra lines of normalized minimum cost one, a valid upper bound is $B(d+3,L)-2$ with minimum costs four in $L$. Indeed the tree budget is $d+3$ and we may enlarge the root class to $R$, including paths.

Let $H(d,k,l)$ bound the first two layers $a=0,1$ with $b<k$ in layer one alone, together with $l$ independent lines of normalized minimum cost two. Use $k=\infty$ for no restriction. Define
$$
I(b,e,k)=re-r(r-1)/2,\qquad r=\max(0,\min(e,k-b)).
$$
This counts pairs $(i,j)$ with $b\le i<k$ and $i\le j<b+e$. Set $H(d,0,0)=F(d)$. Otherwise take the largest of these alternatives.

1. For $l>0$ and $d\ge2$, include $H(2d-1,k,l-1)$. A first extra line permits at most $d-1$ terms in total.
2. For each $0\le 2b\le d$ put $e=d-2b$ and include
   $$
   (d+2+\Delta(e)+I(b,e,k))2^{b+\min(b,k)+l}.
   $$
   If a layer-zero move beginning with short arm $b$ goes first, it leaves at most $b+\min(b,k)$ rows below $b$. Every surviving pair in the other rows has long arm less than $b+e$, giving the displayed finite counts. Charge those counts and the first move, then use the bound for independent lines.
3. For each $b<k$ with $0\le 2b\le d-1$, put $e=d-1-2b$ and include
   $$
   H(d+1+I(b,e,k),b,l).
   $$
   If a layer-one move beginning at row $b$ goes first, charge that term and all remaining terms in layer-one rows starting at $b$ or higher. The row cutoff decreases, with layer zero still available.

The recursion decreases the line count or strictly decreases the row cutoff while keeping the line count fixed. In particular
$$
H(9,\infty,0)=H(5,\infty,1)=N-2,\qquad H(8,\infty,0)=6\,442\,450\,940.
$$

For one unrestricted unsorted pair and $l$ independent lines, all with normalized offset zero, use the bound $G(d,l)$. A first pair leaves at most $d$ additional lines. A first line contributes at most $d+1$ terms in total. Thus take the larger of $(d+2)2^{d+l}$ and, for $l>0$, $G(2d+1,l-1)$.

The next two tables cover the larger starting classes. The indices are the first stem $a$ and short arm $b$. For every later stem at least $a$, surviving arms either begin below $b$ or both lie in $[b,b+e)$ for $e=d-a-2b$. This holds for moves below budget as well.

**Three layers at $d=4$.** If $a=0$, each layer contributes at most $b$ lines and $\Delta(e)$ finite terms. If $a=1$, layer zero remains unrestricted and each of the higher layers contributes at most $b$ lines of offset at least one and $\Delta(e)$ finite terms. If $a=2$, charge three finite terms for $b=0$ or keep a single line of offset two for $b=1$. Let $L_j$ denote $j$ copies of four.

| $a,b$ | Shifted endpoint bound | Value |
|---|---|---:|
| $0,0$ | $6+3\Delta(4)$ | 36 |
| $0,1$ | $(6+3\Delta(2))2^3$ | 120 |
| $0,2$ | $6\cdot2^6$ | 384 |
| $1,0$ | $B(20,L_0)-2$ | 4,090 |
| $1,1$ | $B(10,L_2)-2$ | 196,602 |
| $2,0$ | $H(8,\infty,0)$ | 6,442,450,940 |
| $2,1$ | $H(5,\infty,1)$ | $N-2$ |

**Unrestricted stems at $d=3$.** For all later stems at least $a$, the finite arm pairs now give at most $\Delta(e)$ lines varying the stem. Each short arm below $b$ gives one unsorted plane varying the stem and the long arm. For $(1,1)$ layer zero and an unsorted plane remain. A first plane move has sum at most three, since the stem costs at least one. This leaves three extra lines at most. A first layer-zero move at row $i$ instead leaves at most $i$ lines and $\Delta(4-2i)$ finite points beside that plane. This gives
$$
J=\max\Big(B(8,L_3)-2,\ \max_{0\le i\le 2}G(5+\Delta(4-2i),i)\Big).
$$

| $a,b$ | Shifted endpoint bound | Value |
|---|---|---:|
| $0,0$ | $5\cdot2^6$ | 320 |
| $0,1$ | $G(4,1)$ | 5,632 |
| $1,0$ | $B(7,L_3)-2$ | 786,426 |
| $1,1$ | $J$ | 209,715,200 |
| $2,0$ | $H(4,\infty,1)$ | 25,165,820 |
| $3,0$ | Previous table | $N-2$ |

To attain the bounds needed here, play the highest available stem first, exhaust it by an optimal sorted-pair sequence, then decrease the stem by one and repeat. An initial local pair allowance $v$ becomes $F(v)$ on decreasing the stem, since the budget rises by the length played and dropping the stem saves one vertex. The shifted endpoint for unrestricted stems at $d=3$ is achieved by stems $3,2,1,0$ with local allowances $0,2,8,92$. The three layers at $d=4$ use $2,8,92$ and the two layers at $d=9$ use $8,92$. All three finish at $F(92)=N-2$.

### Paths can be charged sharply

For the cases that reach the bound we need the following argument. Suppose the first pure path occurs at turn $h$. Then at most $h$ path terms occur, and every later nonpath has height at most $h-1$. Take the finite set of nonpaths of height at most $h-1$ still allowed by the prefix strictly before this path, up to isomorphism. This set is downward closed within nonpaths. If at least half its members have size at most $h$, the affordable members can all be played from $h$ in descending size, with equal-size ties arbitrary. Indeed an equal-size embedding would be an isomorphism. If the best endpoint using nonpaths alone is $Q$, there can be at most $2(Q-h)$ later nonpath terms. If there is no path, the endpoint is already at most $Q$. Otherwise the full endpoint is at most $h+h+2(Q-h)=2Q$. The bound is attained by taking an optimal nonpath sequence and appending $P_Q,\ldots,P_1$.

For one-fork trees $U^a(K(1+b,1+c))$, let $L=h-3-a$. The height limit gives $0\le b\le c\le L$. An unaffordable point $b+c>L$ maps to
$$
(b,c)\longmapsto (L-c,L-b).
$$
This is an injection into affordable points of the same stem. Both coordinates decrease, so the partner stays in the allowed set. The diagonal $b+c=L$ is unused. This supplies the required half, even if many paths were mixed into the original play. We will also use two small extensions of this pairing.

## The six possibilities at turn 5

For upper bounds assume the tree has five vertices. A smaller binary choice can be enlarged by unary parents and every continuation remains legal. The possible trees are
$$
P_5,\quad K(1,3),\quad K(2,2),\quad U(K(1,2)),\quad J_2,\quad [P_1,C].
$$
With two forks the minimum size is five and there is only one such shape. The one-fork cases distribute two additional vertices among the stem and two sorted arms.

### The two-fork choice

Playing $[P_1,C]$ leaves all paths and exactly the one-fork class among nonpaths. Indeed a tree with at least two forks contains a pair of comparable forks, which admit $[P_1,C]$. The one-fork class from turn 6 has normalized budget 3. Comparison agrees with coordinatewise order on $(a,b,c)$ since a fork must map to a fork. The unrestricted-stem table and its attaining sequence give endpoint $N$. The path argument yields exactly $2N$.

### A two-vertex stem above a cherry

Playing $J_2$ means all later forks are at depths zero and one, measuring depth in edges. Enlarge the next choice to size six by extending a leaf. No new fork is created. The possibilities are
$$
P_6,\quad K(1,4),\quad K(2,3),\quad U(K(1,3)),\quad U(K(2,2)),\quad
[P_2,C],\quad [P_1,K(1,2)].
$$

**Choice $[P_2,C]$.** Every further tree with at least two forks must have a root leaf and a child fork. The nonpaths are covered by the three layers
$$
K(1+b,1+c),\quad U(K(1+b,1+c)),\quad [P_1,K(1+b,1+c)].
$$
Their costs are $3+a+b+c$ for layer $a=0,1,2$. Coordinatewise increase in $(a,b,c)$ gives an embedding, using the child fork in the third layer. By the three-layer table the nonpaths have endpoint at most $N$ from turn 7.

For the path pairing the third layer has $L=h-4$ just like the second because their heights agree. Its cost is one larger, so its unaffordable points include $b+c=L$. Pair points strictly above the diagonal by reflection as before. For an unaffordable diagonal point delete the root leaf, obtaining the unused affordable diagonal point in the second layer. All partners still avoid the earlier prefix. Hence the full endpoint is at most $2N$.

**Choice $[P_1,K(1,2)]$.** Any fork below a branching root must be a cherry. The first two layers remain, and the remaining nonpaths are $[P_j,C]$ for $j\ge1$ and $[C,C]$. Grant the latter singleton first. From turn 8 the two layers have $d=5$, and the independent line $[P_j,C]$ has cost $5+(j-1)$, offset two in normalized units. The extra-line bound gives endpoint at most $H(5,\infty,1)+2=N$.

At a first path turn $h\ge7$ the additional singleton is affordable. The surviving line is an initial segment of $1\le j\le h-2$, and $j\le h-4$ suffices for affordability. This covers at least half of any such segment. Thus the full endpoint is again at most $2N$.

**Attainment in these two cases.** For the first choice play $[P_1,K(2,2)]$ at turn 7 followed by $[P_1,K(1,j)]$ for $j=4,3,2,1$. For the second play $[C,C]$ at turn 7 followed by $[P_j,C]$ for $j=4,3,2,1$. All these additional trees have at least two forks. At turn 12 the two lower layers are unrestricted in both plays. The two-layer construction starts with normalized budget 9 and ends at $F^2(8)+2=N$. Appending paths gives $2N$.

### The remaining choices after the two-vertex stem

Binary trees of height at most $d$ have count $q_d$ with $q_0=0$ and $q_{d+1}=1+q_d(q_d+3)/2$, by choosing zero, one or two unordered children. Here $q_4=66$ and $q_5=2278$. A first $P_6$ leaves at most $q_5$ terms. A first $K(1,4)$ leaves a top branching subtree of height at most four and at most one unary ancestor, plus a line of paths. A first $K(2,3)$ allows a fork with a child of height at least three only when the other child is a leaf. For trees of height greater than four this leaves paths, $K(1,j)$, $U(K(1,j))$ and $[P_1,K(1,j)]$. Indeed a long branch leaving the root can have only its initial vertex as another fork. Hence $q_4$ finite terms and four lines suffice. All three bounds are below $2N$.

**Choice $U(K(1,3))$.** Every child fork at depth one has type
$$
D_0=C,\quad D_1=K(1,2),\quad D_2=K(2,2).
$$
These form an increasing chain. Besides $R$, the classes are three unary terms $U(D_i)$, six terms $[D_i,D_j]$ with $i\le j$, and three lines $[P_{1+k},D_i]$ of cost $5+i+k$. Split by turn 7.

* A move of $R$ leaves at most six lines within $R$. Grant all nine finite terms and use at most nine lines, giving $17\cdot2^9$.
* A unary term $U(D_i)$ leaves at most two unary terms, at most three terms with two child forks, and at most two lines, since each child fork must have index below $i$. The bound is $B(13,\{5,5\})$.
* The only affordable two-child-fork term is $[C,C]$. It eliminates its whole class. The bound is $B(11,\{5,5,5\})$ after granting the unary terms.
* For $[P_{1+k},D_i]$ we have $k+i\le2$. Each line of index at least $i$ has at most $k$ further points. Grant up to six such points and the nine finite terms. The at most two lower lines give $B(23,\{5,5\})$.

**Choice $U(K(2,2))$.** Child forks now have type $D_j=K(1,1+j)$ for $j\ge0$. Besides $R$ we have

* $Q(i,j)=[P_i,D_j]$ for $i\ge1$, and $Q(0,j)=U(D_j)$, with cost $4+i+j$,
* $S(i,j)=[D_i,D_j]$ with $0\le i\le j$, of cost $7+i+j$.

Coordinatewise increase suffices within either class. A root pair $(x,y)$ embeds in $Q(i,j)$ if $x\le i$ and $y\le j+2$. It embeds in $S(i,j)$ if $x\le i+2$ and $y\le j+2$. These tests also hold for $x=0$, using height. Thus if $R$ appears first at turn 7 or immediately after the first $S$ at turn 8, each surviving class lies in at most seven lines and $9\cdot2^{21}$ suffices.

If $Q(i,j)$ appears first at turn 7, later $Q$ terms use at most three lines of minimum cost four. When $i\le2$, any $S$ with larger index at least $j$ admits this $Q$, so at most $\Delta(j)\le6$ terms of $S$ survive. For $i=3$ we have $j=0$ and only $S(0,0)$ can survive. This gives $B(14,\{4,4,4\})$.

Otherwise $S(0,0)$ occurs at turn 7 and eliminates every $S$. If $Q(i,j)$ follows at turn 8, then $i+j\le4$. Split the surviving $Q$ plane at the first failed coordinate. For each first coordinate $k<i$ the minimum cost is $4+k$. For each second coordinate $k<j$ and first coordinate at least $i$ the minimum is $4+i+k$. These are at most four lines, giving $B(9,\{4,5,6,7\})$. This exhausts the cases, since a play that ends before its next split is already short.

## The four remaining choices at turn 5

**Choice $P_5$.** At most $q_4=66$ terms remain.

**Choice $K(1,3)$.** Each nonpath is a stem above a fork whose child subtrees have height at most two. These child subtrees are drawn from the leaf, the two-vertex path and the cherry, giving six unordered pairs. Thus seven lines including paths give endpoint at most $6\cdot2^7$.

**Choice $U(K(1,2))$.** Every fork below the root is a cherry. Besides $R$ we have one line $J_a$ for $a\ge1$, the terms $Q(i,j)=[P_i,J_j]$ for $i\ge1,j\ge0$, and $S(i,j)=[J_i,J_j]$ for $0\le i\le j$. The $Q$ costs are $4+i+j$ and the $S$ costs are $7+i+j$. Again the two root-pair tests in the preceding case apply, since $J_j$ has height $2+j$.

* If the move at turn 6 is in $R$, each of $R,Q,S$ has at most five surviving lines. With the $J$ line the endpoint is at most $7\cdot2^{16}$.
* If $J_a$ occurs at turn 6 then $a\le3$. All remaining $J$ indices are smaller. An occurrence as a child in $Q$ or $S$ needs index at most $a-2$, since the parent gives one extra stem step. Thus at most two unary terms, three terms of $S$ and two lines of $Q$ remain beside $R$, giving $B(12,\{5,5\})$.
* If $Q(i,j)$ occurs then $i+j\le2$. There is at most one remaining line of $Q$. Only $S(0,0)$ can survive since $i\le2$ and $j\le1$. Grant that point, and the two lines including $J$ give $B(8,\{4,4\})$.

**Choice $K(2,2)$.** Every later tree is a comb. Choose the continuing child at each fork, leaving one leaf as its other arm. A comb with $k$ forks has $k+1$ runs of unary steps along its spine, with size $1+2k$ plus their sum. At fixed fork count coordinatewise increase of these runs suffices for embedding. A target fork can also stand in for a unary step by ignoring its extra leaf.

Consider the first comb at turn 6. A path bounds the height as before. Otherwise we may extend the main path to fill the budget.

* With one fork let the two run lengths be $u,v$, where $u+v=3$. Every comb of at least four forks admits this one by taking the $(u+1)$st fork and using skipped forks as unary steps. In a three-fork survivor only the run of index $u$ can be positive, numbering from zero. Indeed, if $u>0$ any positive run before position $u$ allows a match at fork $u$, counting forks from one. If $v>0$ any positive run after position $u$ allows a match at fork $u+1$. For a two-fork survivor with runs $(x,y,z)$ the two tests to avoid are
  $$
  (x\ge u,\ 1+y+z\ge v),\qquad (1+x+y\ge u,\ z\ge v).
  $$
  When $(u,v)=(0,3)$ this leaves $y+z\le1$, giving three lines. When $(u,v)=(1,2)$ this leaves $z\le1$ and either $x=0$ or $y+z=0$, again at most three lines. Reversing the run list and exchanging $u,v$ exchanges the tests and covers the other two choices. One-fork survivors use at most three lines. Including paths and three-fork survivors this gives at most eight lines from turn 7.
* With two forks the initial comb has one unary step. Every comb of three or more forks admits it. Every remaining two-fork comb has a fixed zero in the run position of that unary step. It has two free coordinates of cost five plus their sum. Before a lower fork count appears, this plane has initial sum budget two. Its first move leaves at most two lines of minimum cost five. From turn 8 even granting both lines freely gives endpoint at most $2(2\cdot8-4)-4=20$. If a path occurs next, all later combs have height at most 19. The spine has at most 18 steps, each unary or a fork, giving fewer than $2^{19}$ possibilities. Otherwise the first one-fork term at turn $h\le20$ has $u+v\le17$. Its own layer has at most seventeen surviving lines. In the two-fork layer with fixed zero there are also at most seventeen. For $x=0$ the second test requires survivors to satisfy $y<u-1$ or $z<v$. For $y=0$ the first test forces $x<u$ or $z<v-1$. For $z=0$ it forces $x<u$ or $y<v-1$. Each leaves at most $u+v$ lines. Including paths gives at most 35 lines from turn 21, so the endpoint is at most $21\cdot2^{35}<2N$.

All the strict bounds are below $2N$. Subtracting four from the endpoint $2N$ gives the claimed length. The [nonstar bound](Twelve.md) and the [attaining construction](TreeThree/GreenStem.lean) complete the proof.

## Finite checks and remaining scope

The recursion tables use only integer arithmetic. The six and seven opening lists can also be checked by enumerating unordered unary and binary child sets with the specified vertex sums. The [accompanying Python script](tools/weak_openings.py) checks both lists, the three explicit prefixes through turn 11 and their common residual on binary trees up to size 15, and the recursion tables. It also compares eight descriptions of the remaining trees with direct embedding tests on all 100,408 unlabelled binary trees through size 17, using the shallow cases only when their depth restriction holds. The common residual consists of paths and one-fork trees with stem zero or one. Run `python3 -B tools/weak_openings.py` from the repository root. These finite tests are supplemental. For the general theorem run the [Lean checks](README.md#reproduce-the-verification).
