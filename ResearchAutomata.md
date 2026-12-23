# Counting a whole stretch of optimal play at once

**Status.** The [formal proof](#what-lean-has-certified) covers the finite families, an exact jump of a 196-digit number of moves in the restricted game and a way to reach a position allowing that game. The automaton and the stronger residual claim for the particular prefix below remain a paper argument with [finite checks](tools/automata_experiment.py). No proof says an optimizer visits the position.

## Background and conventions

Use unordered nonempty rooted trees up to isomorphism. An embedding is an injection preserving labels and binary meets. The root may move. Write $x\le y$ for embedding and $|x|$ for vertex count. A legal sequence at turn $a$ starts with a tree of size at most $a$, increments the turn by one per move and forbids an earlier tree from entering a later one. Write $P_a(L)$ for the longest length from a family $L$.

Three sources motivate the argument.

* Bojańczyk, Segoufin and Straubing study closest-common-ancestor pieces in [Piecewise Testable Tree Languages, §5](https://arxiv.org/pdf/1208.5129#page=18). Their forest order matters. Below, matching is over unordered children, so the transition argument is given directly.
* Barozzini, Clemente, Colcombet and Parys use finite tree transductions to analyze downward closures in [Cost Automata, Safe Schemes, and Downward Closures, §4](https://arxiv.org/pdf/2004.12187#page=16). Here a second computation over a recognizer assesses how large an extension of a given input may be. The optimization over successive prohibitions is an additional problem.
* The rooted-tree generating function of Drmota and Gittenberger in [The Shape of Unlabeled Rooted Random Trees, Eq. (2)](https://www.dmg.tuwien.ac.at/drmota/polya6.pdf#page=3) uses unordered multisets of subtrees. For bounded-degree families below, ordinary multiset coefficients suffice.

The argument works in the one-colour game, the nonbinary game and $D$ of [WCompare.md](WCompare.md). In $D$ at least one vertex is 0, no 0 is above another 0, and each 0 has at most one child. We need finite ranks, strict increase of rank under strict comparison, and interpolation between comparable eligible trees. To interpolate, keep the image in the larger tree and delete an extra leaf or splice out an extra unary vertex. If neither exists, a deepest extra vertex is a meet of two retained children, impossible. The eligibility conditions persist between the two endpoints. Avoiding any fixed finite set of forbidden patterns also persists.

## 1. The first turn with a genuine choice

Keep a family $L$ defined by the original game and a finite set of forbidden patterns. Only a move requiring a choice will add a pattern. For $x\in L$ write

$$
 b_L(x)=\sup\{|y|:y\in L,\ x\le y\},\qquad
 R_L(k)=\#\{x\in L:b_L(x)\le k\}.
$$

The value $b_L(x)$ is called its capacity here. It can be infinite. The count $R_L(k)$ is always finite.

An affordable maximal element of the remaining family can be played immediately without loss. If it is absent from a longest continuation, prepend it. If present, move it to the front, shifting earlier terms one turn later. Maximality makes both modifications legal, so only the second situation is possible.

At turn $t$ let $S$ consist of the $s$ moves already spent but still included in $L$. Start with $S$ empty. Maintain that $S$ is upward closed relative to $L$ and $b_L(x)<t$ for all $x\in S$. The real family is $L\setminus S$. Compute the first integer

$$
 j\ge t\quad\text{such that}\quad R_L(j)\le s+j-t .
$$

**Jump rule.** Skip $j-t$ moves, set $s'=s+j-t$, and return endpoint $j$ if $|L|=s'$. Otherwise maximize over a single new forbidden pattern $x\in L$ of size $j$. Recurse from turn $j+1$ with $L'=L\setminus{\uparrow x}$ and count $s'$. As usual, if there are no affordable moves at all, the endpoint is $j$.

Indeed, as long as $R_L(a)$ exceeds the number spent at current turn $a$, some unspent element has capacity at most $a$. Choose a maximal unspent extension of it. This is possible within a finite set and gives an affordable maximal move. Every larger extension has already been spent, so the new move has capacity at most $a$ and both invariants persist. Section 2 gives a finite bound on all finite capacities, so this phase ends. At the first stopping turn equality holds and

$$
 S'=\{x\in L:b_L(x)\le j\}.
$$

Every spent element has size strictly less than $j$. Thus every rank-$j$ tree in $L$ is unspent. If a longest continuation instead starts with $y$ of size below $j$, then $b_L(y)>j$. Interpolation yields an extension of size $j$ which is unspent. Insert it immediately before $y$. It cannot enter later moves by transitivity, a contradiction. After playing the chosen $x$, no spent tree is deleted since their ranks are smaller. The surviving capacities cannot increase. This proves the recursion and explains why no identities of spent trees are needed.

To find $j$ from a histogram, start at $t+R_L(t)-s$. For each higher finite capacity in increasing order, if it is at most the current endpoint add the whole count at that capacity. At the first gap stop. This skips even stretches where later affordable maxima were initially too large. The only repeated work at this stage is over distinct capacity values.

## 2. Computing the finite histogram without listing every type

Here is a finite algorithm for the histogram at a **fixed** $L$. Its general version is a paper construction. The experiment implements it only for special families.

Take all rooted subtrees of the patterns specifying eligibility and the current prohibitions. Include the 0 singleton in $D$, and the three-leaf star for the nonbinary requirement. Each tree has a state $q$ recording which patterns in this list enter it. Let $Q$ be the productive states and $K$ the larger of 1 and the maximum child arity in the list.

At a node a pattern either enters a child or matches the root label and assigns its child patterns injectively to distinct children whose states admit them. This equivalence follows by taking meets at the matched root. Thus the transition uses just the root label and the count of each child state truncated at $K$. A count recorded as $K$ allows any number at least $K$. The states and their productions can be constructed by closure from the leaves. Acceptance depends on the final state.

A tree with $K$ or more equal-state siblings can duplicate one arbitrarily often. A tree with a repeated state down a path can repeat the context between the occurrences. Both constructions preserve the final state and give extensions of the original tree. Therefore an upper bound on any finite capacity is

$$
 B=\sum_{i=0}^{|Q|-1}((K-1)|Q|)^i .
$$

Indeed any extension exceeding this bound would allow pumping by one of the two tests. Only the patterns needed by the current family appear here. The cutoff in [ProfileResearch.md, §4](ProfileResearch.md) has a different degree estimate and can be smaller.

For a source $x$ compute the vector

$$
 M_x(q)=\sup\{|y|:q(y)=q,\ x\le y\}.
$$

Use a distinct bottom value for an empty set. A finite nonempty value is at most $B$, by the same pumping argument with a specified final state. Write $U(q)$ for the supremum without the condition $x\le y$.

* Compute $U$ using the productive productions. A saturated count or a cycle in the child-to-parent graph gives infinite size at that state and all its successors. The remaining productions form an acyclic graph, so take maxima of one plus the child sums.
* For a matched root of $x$, examine target productions of the same root colour. Assign source children to distinct slots of those productions. Each assigned slot contributes the corresponding child's $M$ at that slot's state. An unassigned slot contributes $U$. A bottom value in an assigned slot disallows the assignment. Add one and maximize. For a saturated count, allow enough slots to fit every source child of that state. A feasible assignment then gives infinity since spare copies can be added.
* To include a dive, close these maxima along the child-to-parent graph. Each edge designates one child in a production and adds one plus the sum of $U$ for the other slots. Saturated counts give infinite edge weight. A reachable cycle has positive weight and gives infinity, as does a reachable infinite edge. Maximize over the remaining acyclic paths, including the empty path. The result is exactly $M_x$ by decomposition at the image of the source root.

For accepted $x$, capacity is the maximum over accepting states. To count inputs by capacity, use the finite signature $(q(x),M_x)$ and retain only signatures with finite $M_x(q(x))$. No accepted input of finite capacity is lost. Every child of a retained input has finite value in its own state, strictly smaller than its parent's value in the parent's state. Indeed replacing that child by a same-state extension preserves the parent state and extends the parent. Moreover, each child state occurs fewer than $K$ times or the parent would pump.

Consequently close the signatures from leaves under multisets with at most $K-1$ children per state, discarding infinite own-state values. For each output signature, sum over all generating root colours and multisets of child signatures. If a child signature has $c$ types and is used $m$ times its factor is

$$
 \binom{c+m-1}{m}.
$$

Multiply the factors for the different child signatures. This calculation runs in increasing order of the own-state value. It counts each isomorphism type exactly once since the signature is deterministic and the children form an unordered multiset. Aggregate the accepted signatures by their capacities to obtain the histogram.

The state space can be huge. A genuinely new forbidden pattern changes the recognizer. Nothing here bounds the number of such choices by a small quantity or permits reusing an old histogram after an arbitrary choice.

## 3. An exact conditional jump in D

Write $U_0$ for the family in $D$ where every zero is a leaf. After forbidding $101$, the remaining trees are exactly $U_0$ and the trees $0(T)$ with $T$ a nonempty all-1 tree. Indeed every nonterminal zero with a strict ancestor gives $101$. Each element of $U_0$ has arbitrarily large extensions by prepending unary 1s. A pattern $0(T)$ can enter only the second family, where it compares by the payload $T$.

Let $R(d,h)$ contain all payloads of maximum degree at most $d$ and edge height at most $h$. This is the principal ideal of the full $d$-ary tree of height $h$, by the child matching criterion. The type count $C$ and maximum size $M$ including the additional zero in the latter are

$$
 C(d,0)=1,\qquad C(d,h+1)=\binom{C(d,h)+d}{d},\qquad
 M(d,h)=1+\sum_{i=0}^h d^i .
$$

The binomial counts multisets of at most $d$ children. In a union of such ideals, a payload's capacity is the largest $M$ among the rectangles containing it. Intersections take the minimum in each coordinate, so inclusion-exclusion supplies the histogram.

Consider

$$
 L=U_0\ \cup\ \{0(T):T\in R(3,5)\cup R(2,10)\}.
$$

Exactly $C(3,5)-C(2,5)=167\,321\,084\,032\,306\,100\,365\,938\,146\,775\,920$ types have capacity 365. The other $C(2,10)$ finite types have capacity 2048. The first count already suffices to reach the second threshold. Hence for the 196-digit integer $s=C(3,5)+C(2,10)-C(2,5)$,

$$
 \boxed{P_{365}(L)=s+P_{365+s}(U_0).}
$$

For a direct lower bound, play in increasing capacity and break ties by decreasing size. No such term enters $U_0$. For the reverse inequality, delete the finite-sector moves from any play and let its $U_0$ moves start at $365+s$. All of them still fit. The first sector makes the second affordable, even though starting on turn 364 would allow no immediate maximum.

### A legal route to this position

This example is reachable from $D$ on turn 4. Use strings for paths and parentheses for unordered children.

1. Start with $1011$ and $1101$. Starting at turn 6, generate trees with root 1, $r$ copies of $01$, $b$ extra 0-leaves and $c$ extra 1-leaves. Run $r=2,1$ in that order. At each new $r$ run $b$ from the then-current turn minus $2r+1$ down to zero. For each new pair run $c$ from the then-current turn minus $2r+b+1$ down to zero. Stop at **348 moves total**, including the initial two. The root with multiple arms must match the root, so the lexicographic decrease of $(r,b,c)$ prevents an earlier term entering a later one. The initial two require greater tail length or zero depth. All 348 contain $101$.
2. Play $101$ itself. All earlier prohibitions are now redundant.
3. Use the 12 minimal $0(T)$ cuts generated below. The next turn is 365.

For general $1\le h<H$ the unwanted payloads have a four-way fork, a path of $H+1$ edges, or both a three-way fork and a path of $h+1$ edges. For the third condition start with a path of $h+1$ edges. At each nonterminal position allow either two additional leaves, or one additional child that is itself a three-way fork. These witnesses suffice. If the fork lies on a long path, retain it as a nonterminal vertex when shortening the path and keep two side branches. Otherwise take the split between the path and the fork. At depth at most $h$, use that split as the attachment including a separate fork. At greater depth the route through the fork already gives a sufficiently long path through a nonterminal fork. Conversely every witness forces the indicated violations. Delete dominated witnesses and duplicates, then wrap each in a 0-root. They are pairwise incomparable and none contains $101$. The experiment checks the actual sizes and prefix legality.

## 4. Reproducible tests and limits

Run `python3 tools/automata_experiment.py` from the repository root with assertions enabled. The script checks the 361-move prefix, tests 12,188 payload and parameter combinations, verifies a complete small histogram and compares two optimizers in 21 capped games using 227 types of size at most six. The capped game from turn 4 gives length 207. The script also checks the two J constructions in [ResearchChains.md](ResearchChains.md).

The conditional jump uses a fixed finite union of bounded families. It does not show that optimal play enters this union. Finding a useful rule for which *new* prohibition to choose remains the main obstacle.

## What Lean has certified

[Capacity.stages](TreeThree/Capacity.lean) uses the schedule of a finite family to put whole groups before the remaining game. [Capacity.rectangleJump](TreeThree/CapacityBox.lean) applies it to two families of trees. Each has one 0 at the root with one entirely green child tree. Bound the degree and edge height of that tree by $(3,5)$ or $(2,10)$. First play the part of the first family outside the second, then the second family, then trees whose zeros are all leaves.

The kernel checks the exact count $s=C(3,5)-C(2,5)+C(2,10)$ and $10^{195}\le s<10^{196}$. [Capacity.certified](TreeThree/CapacityJump.lean) proves the equality
$$
P_{365}(\mathrm{Region})=s+P_{365+s}(\mathrm{Leaves}).
$$
Here Region is exactly the union of the two finite families and Leaves. The counting recurrence works with unordered children, and a falling factorial evaluates the binomials with small lower argument.

[Capacity.concrete](TreeThree/CapacityPrefix.lean) supplies a legal prefix from D by a different construction from the experiment. Every preliminary move contains 101, which is absent from the entire region. Thus $361+s+P_{365+s}(\mathrm{Leaves})\le L(D)$. The verified prefix can leave **additional** legal moves. The stronger claim that the full residual after the experimental prefix equals Region is still a paper argument with finite checks. No proof says that an optimum must pass through either prefix.
