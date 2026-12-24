# A forced order inside every pair row

**24 December 2026 UTC.** [FanCut.uppercase](TreeThree/FanRows.lean) proves an order constraint in every longest uppercase TREE(3) play. It applies to all five rows of [the pair reduction](FivePair.md). After a strict pair prefix in each row, a single variable tree remains. The largest nonleaf count among its vertices of maximum outdegree determines which block it belongs to. All blocks occur, in decreasing order, and each is separately longest at the time it starts.

The number of blocks in these five single-tree segments at this level of the decomposition is $5(2^{48}-2)=1\,407\,374\,883\,553\,270$. Strict pair prefixes intervene between segments. The block count gives no lengths and leaves both global bounds unchanged. This is an uncapped result with one additional vertex allowed at every step.

## What the levels measure

Use monochromatic unordered rooted trees with injective meet-preserving comparisons. Roots may move. Write $P(s,A)$ for the maximum length in class $A$ from first allowance $s$, measured in vertices.

Fix $d\ge7$. A middle tree has maximum outdegree at most $d$ and contains $D_1$, where $D_i$ is the root with $i$ two-vertex arms and $d-i$ tips. The test for $D_i$ is exactly the existence of a vertex with $d$ children of which at least $i$ are nonleaves. Indeed the image of the branching root must use $d$ distinct child branches, and a two-vertex arm needs at least two vertices in its branch. The converse follows by choosing these arms. Thus the level is the maximum such nonleaf count over all degree-$d$ vertices, including ones far below the root.

Write $C_j$ for the middle trees of level at most $j$ and $H_j$ for those of level exactly $j$. In Lean these classes use [embedding tests](TreeThree/FanBase.lean) via [classAt](TreeThree/FanCommon.lean) and [H](TreeThree/FanFactor.lean). A small example distinguishes order from [compulsory membership](InsideFive.md). Give a root $d$ two-vertex arms. In a second tree give the root a path of $d+1$ vertices as one child branch and $d-1$ tips. They each cost $2d+1$ and neither embeds into the other. The first has level $d$ and the second level one. At the starts below, both must occur and the first must precede the second.

## Exact reduction

Take $s\ge1000d$. Put $s_d=s$ and, in descending order from $i=d$ to one, set
$$
  s_{i-1}=s_i+P(s_i,H_i).
$$
[FanCut.exactSingle](TreeThree/FanFinal.lean) proves $P(s,C_d)=s_0-s$. The [stronger statement](TreeThree/FanOrder.lean) gives an ordered partition of **every** optimum. At level $i$ the play is optimal on $H_i$ with first allowance $s_i$. It is nonempty because $D_i$ fits. A unary extension above the root stays in the level, so the first term has exactly $s_i$ vertices. No claim of full cost on every subsequent turn is needed.

For the actual rows let $b=2^{48}$, $d=b-2$ and $r$ be the number of spare vertices at the start of the normalized pair game. Let $p(r)$ be the length of its longest strict pair prefix. For all $r\ge2$,
$$
  a(r)=p(r)+P(b+r+p(r),C_d).
$$
Here $a$ is the pair length used in the [fivefold iteration](FivePair.md). The [earlier strict supply](TreeThree/InsideDepth.lean) ensures $b+r+p(r)\ge1000d$. The new [exactPair and exactRest](TreeThree/FanFinal.lean) give the descending recurrence at that input, including $p(2)=1+g$ with $g$ the [remaining strict maximum](InsideOpening.md).

The [projection](TreeThree/FanProject.lean) keeps an ordered correspondence when changing the fixed upper component of a triple to the common one. The two constant components of each single term then leave one middle tree by [MiddleSingle.arm](TreeThree/MiddleSingle.lean). [Layout](TreeThree/FanRows.lean) gives the actual starts in terms of the preceding row lengths. The first seven triples precede these five rows. The triple sequence starts on original turn 844424930131972, so the first pair row starts on turn 844424930131979. The starting times of its single segment and later rows remain unknown.

## Why the cuts are compulsory

Fix $2\le j\le d$. Call $H_j$ high and $C_{j-1}$ low. No high tree enters a low one. Suppose an optimum first goes low at allowance $h$ with tree $p$. Two exchanges show that any high tree played later already fits at $h$.

### Encoding the trees that avoid p

[FanCut.code](TreeThree/FanFinal.lean) handles every tree of maximum outdegree at most $d$ avoiding a low pattern of size at most $h$. Its image is low, contains $D_1$ and has a branching root. A comparison of images implies the corresponding input comparison. The [multiplier](TreeThree/FanCode.lean) used by Lean at $h\ge1000d$ is $q=(10h+2)^{80h}$.

A state represents an avoided subtree with $m$ children. A child of the input is regular if every one of those $m$ patterns enters it separately. Every other child can be assigned to a missing pattern. The [counts](TreeThree/FanRegular.lean) and [partition](TreeThree/FanPartition.lean) give these cases.

| State and input root | Output degree | Slots for calls on this same state | Remaining children |
|---|---:|---:|---|
| $m<d$ | $d-1$ | $d-2$ | One header |
| $m=d$, input degree below $d$ | $d-1$ | $d-1$ | None |
| $m=d$, input degree $d$ | $d$ | $j-2$ | One header and $d-j+1$ tips |

In the first case $m$ regular children would realize the pattern at the root. In the third case at most $j-1$ pattern children are nonleaves. With that many regular children one could assign the nonleaves and fill the rest with tips. In the second case every input child stays in the same state. The recursion includes a leaf pattern, for which the avoidance domain is empty.

The [markers](TreeThree/FanLift.lean) at a state start with a binary list $A$ containing $D_1$ and an absent marker from every child state. Each assigned child is encoded in the state for its missing pattern, so that payload cannot contain $A$. A lift joins $d-1$ copies under a new root for $m<d$. For $m=d$ it joins $j-1$ copies and enough tips to make $d$ children. Lift three times to obtain $B,C,Z$ in order. All four markers are low, each enters its successor, and each lift strictly increases size.

[The header](TreeThree/FanHeader.lean) is a binary list with exactly $d$ entries, terminated by $B$. With $U$ a unary parent and brackets a new root, encode payload $X$ assigned to child $i$ by
$$
  [U^i[U^{2d-i}A,\ell],X],
$$
where $\ell$ is a leaf and $0\le i<d$. Vacancies use a leaf payload. The equal-size first components force matching indices. The marker tests give a subsequence comparison of the entries, which at equal lengths fixes every position. The header takes $B$, strictly exceeds its size and misses $C$. Positions record a choice made by the encoder. No sibling order is imposed on the original trees.

Unused recursive slots contain $C$. [Every output](TreeThree/FanWrite.lean) takes $C$, strictly exceeds its size and misses $Z$. This includes $j=2$ in the last line of the table, where the header is the only nonleaf child. A whole code diving into a target branch must reach a genuine recursive slot. At [aligned roots](TreeThree/FanFrameSafe.lean) the last two cases are incompatible by degree in one direction and by the number of children taking $C$ in the other. In a single case the recursive slots match among themselves. The header, if present, must then take the header. [Reflection](TreeThree/FanReflect.lean) combines the two sets of child comparisons without duplicating any input occurrence. [Cost accounting](TreeThree/FanPrice.lean) charges each input child once. The [state bound](TreeThree/FanBudget.lean) allows $(10h+2)^{6u}$ vertices for the absent marker of a pattern of size $u$. [Induction on that size](TreeThree/FanCompile.lean) closes the construction.

### Three positions of a long comb

Take a binary comb with two forks and three variable runs of unary vertices. [Three families](TreeThree/FanTests.lean) put it above $D_j$, in place of one two-vertex arm of $D_j$, or beside $D_j$ under a binary root. In each family comparison forces the three run lengths to compare coordinatewise.

For each family a tree from the preceding high prefix must embed into a member. Otherwise the [controlled triple construction](src/ControlledTriple.lean) gives a legal high continuation long enough to afford the code at allowance $q(h+2)$. Replace $p$ and replay every term after it with $q$ copies of its code, padding by $q-1$ down to zero unary parents. The branching root lets us remove target padding in a comparison. This [replay](TreeThree/FanReplay.lean) gains moves, contradicting [maximality](TreeThree/FanHit.lean).

A prefix tree costs at most $h$. Compressing unused unary positions therefore lets us bound the runs needed to witness each hit. A [sufficiently long chain of forks](TreeThree/FanHeight.lean) in a later high tree must realize one of the three arrangements. The meet of a branch of that chain with the marked degree-$d$ vertex determines the case. This contradicts one of the prefix hits. Together with the degree bound the exclusion gives a [bounded chart](TreeThree/FanBound.lean) for every later high term. The [chart](TreeThree/FanChart.lean) records the branching pattern separately from the possibly unbounded unary lengths.

### What if a later high tree is too large?

Suppose it costs more than $h$. Prune down to its copy of $D_j$ while preserving that witness. Use the available high prunings starting at size $h$. They earn enough turns to put $[U^4p,F]$ next, with $F$ ranging over a controlled family of binary combs. These low terms pay for the chart overhead.

Now replay a low term $X$ as $U^2[p,X]$ and a high term $T$ as $[[p,p],L(T)]$ with $L(T)$ its binary chart. The placements of $p$ exclude comparisons between the two types and prevent the preliminary terms from entering either type. Binary joins create no new degree-$d$ site. The [tag comparison](TreeThree/FanTags.lean) and [payment proof](TreeThree/FanPay.lean) give a longer play, a contradiction.

Consequently every later high tree fits at the first low turn. [Phase.cut](TreeThree/Phase.lean) moves those trees forward. If any one moved, the delayed first low tree could be extended by one unary parent and inserted before its old copy. This would gain another move. Hence the original optimum was already separated. Repeating the argument proves the order at all levels.

## What is left

The lengths $P(s_i,H_i)$ and $p(r)$ remain unknown. One concrete target is the highest level, where the first tree must use all $s$ vertices and contain a vertex with all $d$ children nonleaves. The proof at the next cut needs a whole class at its start. A prescribed earlier prefix may destroy the replacement families. [Earlier methods and source checks](PRIOR_ART.md#descending-levels-in-five-rows) include the list and replay techniques reused here.
