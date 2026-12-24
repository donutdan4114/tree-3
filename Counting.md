# Counting the end of the first unresolved block

**Once the test below succeeds, one finite count and a yes/no question give the exact remaining length.** In the first of the [six compulsory blocks](Fusion.md#six-compulsory-blocks), the test is guaranteed to succeed by roughly one third of the way through. Our [earlier calculation](Refinement.md#what-remains-after-the-one-colour-block) still left a smaller optimization there. The [first three moves](ThirdStar.md) are forced. How to choose the remaining moves and evaluate this count at the actual scale is open.

[A separate division](MarkedBlock.md) now gives two independently optimal parts after the initial two moves. A proposed [extension to multiple chains](Rays.md) would let us count the remainder from about one eighth of the way through. The extension is a paper argument.

## Which game?

Each move consists of three unordered, rooted, one-colour trees. One move fits in another if we can pair their arms bijectively so that each embeds into its partner. Embeddings are injective and preserve all pairwise lowest common ancestors. The root may move down. An earlier move may never fit into a later one.

| Game | Arm sizes | Minimum cost $b$ |
| --- | --- | --- |
| Pair | $1$, at least $3$, at least $3$ | 7 |
| Three | All at least $3$ | 9 |

Cost is the sum of the three sizes. Start with allowance $t$ and add one per move. See the [Lean definitions](TreeThree/TrioMoreNatural.lean). In the first unresolved block $t=844424930131967$ for Three. The allowance excludes the fixed surrounding vertices. The length $M$ here is the maximum for this **one block**.

## The test and the answer

Fix any legal prefix of $p$ moves. Write $s=t+p$ for the next allowance and $m$ for the best remaining length. A shape is *live* if no move in the prefix fits into it. Count shapes up to mutual embedding, so permuting arms or renaming vertices does not affect the count.

1. Count the live shapes of cost **strictly less** than $s$. Call the answer $C$.
2. Check whether any live shape costs **exactly** $s$.
3. If yes, find a cost $k$ between $b+2$ and $s-2$ inclusive with just one live shape. If that search fails, the theorem makes no prediction in this case.

For $s\ge b$ the answers are

| Result of the test | Best remaining length $m$ |
| --- | --- |
| No live shape at cost $s$ | $C$ |
| A live shape at cost $s$ and a qualifying $k$ | $2C+b+1-s$ |

[TagExact.empty and TagExact.localTest](TreeThree/TagExactFinal.lean) give the two cases. [Cheap.unique](TreeThree/TagExactCount.lean) proves the count is unambiguous. These theorems concern optimal continuations from the given prefix, even when that prefix was a poor choice. They specify the count mathematically. The Lean code does not enumerate every shape at the starting allowance.

**When is the test guaranteed to work?** On any longest play, $m=M-p$. It suffices to have

$$
m+2b+2<2s,\qquad\text{equivalently}\qquad M+2b+2<2t+3p.
$$

Thus the constants are 16 for Pair and 20 for Three. [TagExact.actual](TreeThree/TagExactFinal.lean) gives the condition for the first unresolved block as

$$
M<3p+1688849860263914.
$$

The earlier sufficient condition for reducing the optimization to just one large arm had constant 46. The local test above needs no estimate of $M$.

## A small example

Play Three with $t=11$. Start with paths of sizes $3,4,4$. Next play all eleven shapes of cost 10 in which some arm branches. There are three choices of unordered pair of size-three arms, and four choices of the size-four arm. Exclude the one all-path choice. Distinct shapes of equal cost cannot embed into one another.

The allowance is now 23. Any branching triple of cost at least 10 contains a branching triple of cost 10. Keep a three-vertex fork in a branching arm, prune the other arms to size three and retain one more vertex somewhere. Among path triples, the first move rules out two arms of size at least four. Thus the surviving shapes are

* the three cost-nine triples with a fork, and
* one triple of paths of sizes $3,3,j$ at every $j\ge3$.

Cost 11 witnesses the test. The cheap count is $C=3+14=17$. The formula gives $2\cdot17+9+1-23=21$ more moves. First use the three triples with a fork. Now the allowance is 26. Count down from 26 to 9 on the path triples for 18 more moves. [The example script](tools/suffix_examples.py) checks this play directly.

## Why one size is enough

**A tree lemma.** Fix a rooted one-colour tree $T$ with $n$ vertices and any one size $3\le k\le n-2$. Exactly one shape of that size embeds in $T$ if and only if $T$ is a path rooted at an end or a star rooted at the centre. This is [RayShape.criterion](TreeThree/RayShape.lean). Summing over the sizes gives the paper corollary that any other tree with $n\ge5$ has at least $2n-4$ distinct embedded shapes. There is one at every size and at least one extra at each of the $n-4$ indicated sizes.

At a branching root with at least one nontrivial child subtree, [twoSizes](TreeThree/RayAllocate.lean) gives two different allocations of $k-1$ vertices among the children. Their sums of squares differ, ruling out equality even after permutation. [Pruning](TreeThree/RayPrune.lean) realizes both. At a unary root, uniqueness passes down at size $k-1$. A star below the unary root would allow both a branching and a unary top at the chosen size. The base case distinguishes the three-vertex path and fork. Conversely a [path or star](TreeThree/RayCode.lean) has just one shape per size. Compare the different leaf-counting convention in [Clifton et al., Theorem 4.6](https://arxiv.org/pdf/2311.02255#page=11).

**Why a size with one shape occurs.** Pruning a survivor of cost $s$ gives a survivor at every cost from $b$ to $s$. Every live affordable shape must occur in an optimum, up to mutual embedding. If each intermediate cost from $b+2$ through $s-2$ offered at least two, counting the four boundary costs too would force $m\ge 2s-2b-2$. [TagTail.layer](TreeThree/TagTailThin.lean) handles the short ranges as well. If cost $s$ is absent, pruning excludes every higher cost. Then all live shapes can be played in descending cost order.

**What the one surviving shape forces.** Fix a live triple of cost at least $s$. If two arms exceed three vertices, allocate the $k-b$ extra vertices in two different ways, now using the [capacity above size three](TreeThree/TagTailWide.lean). This contradicts uniqueness at cost $k$. For the one remaining variable arm the tree lemma applies at size $3+k-b$. The fixed short arms and the choice of path or star agree across all such triples. [TagTail.lock](TreeThree/TagTailClose.lean) proves the precise nesting property for their embedded shapes.

## Why the formula doubles the count

Pick a live triple $A$ of cost $s$. Preserve its two short arms and vary the remaining path or star. This gives a chain of live shapes, one for every cost from $b$ upwards. Shorter shapes survive by pruning. For a longer shape, any prefix term blocking it cost less than $s$ when played. Its arm matching into the variable arm therefore fits into the corresponding arm of $A$. This would block $A$ too. [TagExact.straight](TreeThree/TagExactRay.lean) proves this extension and identifies all surviving shapes outside the chain.

Every shape outside the chain costs less than $s$ and cannot embed into any chain term. There are $s-b$ chain shapes below $s$, so the number of outsiders is $D=C-(s-b)$. Play all $D$ first in descending cost order, then start at $H=s+D=C+b$ on the chain. This yields

$$
m=D+(s+D-b+1)=2C+b+1-s.
$$

Conversely, if only $q$ outsiders precede the first chain term, that term costs at most $s+q$. All later chain costs strictly decrease. This allows at most $D+s+q-b+1$ moves. Omitting the chain gives at most $D$. Thus **every** optimum plays all outsiders first and counts down from $H$ to $b$ without gaps. The order among outsiders can vary. See [TagTail.counted](TreeThree/TagTailCount.lean), [TagTail.descending](TreeThree/TagTailOrder.lean) and [TagExact.arithmetic](TreeThree/TagExactCount.lean).

For a globally longest play meeting this second case, $M=2H+1-b-t$ and $M$ has the same parity as $t$. The Lean [parity theorem](TreeThree/TagExactFinal.lean) assumes a live shape at the allowance and the numerical cutoff. Neither a value of $H$ nor unconditional parity for the block follows from this argument. Earlier work already uses the doubling argument for the full game. See [prior work and reviewers](PRIOR_ART.md#counting-the-end-of-a-residual-game).

## Why the parity assumption matters

Here is a paper counterexample for arbitrary legal prefixes. For either game and any $t\ge18$, put $c=t-8$. Play every minimum triple containing at least one three-vertex fork. This uses two moves in Pair or three in Three. Only paths remain, since any nonpath arm contains a fork and every arm with at least three vertices contains either a path of size three or a fork.

Subtract three from each nonsingleton arm size and sort. Path matching is coordinatewise. In Three play $(1,1,1)$ to force the smallest coordinate to zero and omit that coordinate henceforth. Now in both games play $(0,c+1)$ and $(7,7)$ at allowances $b+c+3$ and $b+c+4$. They cost $b+c+1$ and $b+14$ respectively. The second avoids the first since $c\ge10$. At $s=b+c+5$ the surviving pairs are precisely

$$
0\le u\le6,\qquad u\le v\le c.
$$

Their maximum $(6,c)$ costs $s+1$. Every legal first move rules it out. Every other shape can be played in descending cost order. Thus $m=\sum_{u=0}^6(c-u+1)-1=7c-15$. The sum $m+s$ is odd, whereas the second case of the formula requires an even sum. A shape at cost $s$ exists, but the intermediate-size test fails. After one more move the new allowance exceeds every remaining cost.

This example works at the actual initial allowance. It starts with a move cheaper than the allowance, so the prefix cannot be globally optimal. [Finite checks](tools/suffix_examples.py) cover $18\le t\le30$ in both games. The example and the all-parameter argument are separate from the Lean verification.

**At the transition itself** there is still a restriction. If a shape $U$ of cost $s+1$ is live just before the next move of an optimal continuation, and that move leaves nothing at cost $s+1$, then every previously live affordable shape embeds in $U$. All selected shapes cost at most $s$ by pruning. A shape avoiding $U$ could supply the extra move needed to include it. [TagPeak.atClosure](TreeThree/TagPeakLayer.lean) proves this as a consequence of the [insertion theorem](TreeThree/Insertion.lean).

## Two tests for the first move

There is also information at the *start* of a Pair or Three game with no prefix. Pick any proposed opening $X$ of cost $t$. Choose one of its largest arms. Make two new triples, each of cost $t+1$.

1. Put a new parent above the root of that arm.
2. Starting again from $X$, add a new leaf directly to the root of that arm.

**In any longest play, $X$ is the opening exactly when both test triples are absent from the entire play**, up to mutual embedding. [TagPeak.probes](TreeThree/TagPeakFirst.lean) proves this. It follows that two longest plays have the same opening if and only if they use the same shapes at cost $t+1$. For the first unresolved block the cost to inspect is **844,424,930,131,968** in the arm game. Cost and turn number are different.

The [insertion test](TreeThree/Insertion.lean) supplies the link. Call a selected shape ready if every selected shape above it is already affordable. The opening is ready. Any eligible move of cost $t+1$ absent from the play must contain every ready move. Otherwise it could be inserted after reordering. Indeed the only possible blocking index in the insertion test is zero. Conversely no selected move of that cost contains a ready move. [Maxed.omittedNext](TreeThree/TagPeakLayer.lean) works for a general preorder with monotone costs. With interpolation, [Maxed.above](TreeThree/TagPeakLayer.lean) determines all higher moves containing a ready move from this one omitted layer.

Why do the two tests suffice? At the level of a tree, a [unary root and an extra leaf](TreeThree/RayExtend.lean) have the original arm as their unique common predecessor of its size. For an arm of size $n$, a cost-$t$ triple fitting both extensions cannot have an arm of size $n+1$. Such an arm would have to equal both extensions. Thus the one vertex lost in each embedding must come from the enlarged arm. Cancelling the unchanged arms leaves the same common predecessor. [TagPeak.shared](TreeThree/TagPeakMeet.lean) handles permutations and repeated arms.

Every optimum starts at full cost. A cheaper opening could be extended and the extension inserted before it. In fact [TagPeak.onlyOne](TreeThree/TagPeakFirst.lean) shows there is exactly one ready move at the initial allowance. The two extensions of one ready full-cost choice are both absent. Every other ready full-cost choice would have to fit into both, forcing equality. A cheaper ready move would have two different ready extensions at full cost after first extending it to cost $t-1$.

This characterizes an opening from partial information about the whole play. It does not tell us which two shapes are absent in an optimum. Also, earlier moves could already have excluded one of the two tests, so the argument cannot simply be repeated after each move.

[Recovery of both moves](Second.md) from the selected shapes at cost $t+2$ and [ten tests for a proposed opening](Probes.md) are now verified in Lean. [Freezing the allowance after one increase](TreeThree/OpeningSixCap.lean) gives an exact answer at the actual Three start, the population of shapes through that cap less six. [Larger caps](Lookahead.md) can change which opening wins.

[Prior work on recovery](PRIOR_ART.md#recovering-the-initial-move-in-pair-or-three) · [Research index](RESEARCH.md) · [Verification](verification.txt)
