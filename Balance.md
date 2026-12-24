# How close must the opening be to three stars?

**Verified in Lean at the actual uncapped input, 24 December 2026 UTC.** This extends the [binary result](BinaryDelay.md) by adapting [the two kinds of replay](OneArm.md). [Sources and reviewer questions](PRIOR_ART.md#balanced-openings).

[Rank code](TreeThree/FullCode.lean) · [Individual arm bound](TreeThree/StarHigh.lean) · [Dividing the spare vertices](TreeThree/StarSpare.lean) · [Final opening](StarOpening.md)

Put $m=281474976710655$, $t=3m+2$, $d=m-2$, $h=2t$. Write $A$ for the star of size $m$ with $d+1$ leaves. An arm is high if it contains $A$, equivalently if it has a vertex with at least $d+1$ children.

**Theorem.** In each of the first $t$ moves of every longest Three play all three arms are high. Every eligible triple costing at most $2t$ with even one arm of degree at most $d$ occurs. In particular the opening has just **two vertices** to spare beyond three copies of $A$. This eliminates the unbalanced openings proposed for the [three-step cap](Lookahead.md) in the real game.

## The rank code with the same degree bound

Let $D_1$ be a leaf and $D_{j+1}$ a root on $d$ copies of $D_j$. The rank of a tree is the greatest $j$ such that it contains $D_j$. All trees of degree at most $d$ and size at most $h$ enter $D_h$ by induction on height. An arm avoiding such a tree therefore has rank below $h$.

Use [the rank construction](DegreeDelay.md#extending-from-paths-to-all-degree-bounded-triples) with the following change. Replace the linear markers $B_j$ by $D_j$. For an input of rank at most $i$, the code has a root of degree $d$. Use $d-1$ slots for actual rank-$i$ children encoded at budget $i$, filling vacant slots with $D_{2i}$. Use the final slot for a binary list of lower-rank children encoded at budget $i-1$, ending in $D_{2i-1}$. This recursion decreases input size. The list is empty at budget 1.

Every code has degree at most $d$, rank exactly $2i$ and size strictly larger than $D_{2i}$. The list has rank $2i-1$ because a binary join cannot raise the largest child rank when $d>2$. The root has only $d-1$ children of rank $2i$, so it keeps that rank. In comparing codes at the same budget, a root cannot dive into the list by rank or a filler by size. A dive into a real continuation reflects by induction on the target. On alignment the $d-1$ high slots take high slots, real ones take real ones by size, and the lists compare. Each source list node has to go to a list node, since its rank exceeds any side code and its size exceeds the terminal marker. Its continuation has to follow the spine by rank, forcing distinct matches for the side codes. As in [Degree §1](Degree.md), this gives a match of the original trees.

Take $Q=D_{2h+1}$. Pad the budget-$h$ code with $2h+2$ unary parents. It now exceeds the height of $Q$ but has smaller rank, so the two are incomparable. Matching padded codes still compares their branching cores. Both types avoid $A$. Put $C=2^{500t}$. The size of $Q$ is less than $d^{2h+1}<2^{48(4t+1)}$. Per input vertex we spend at most $d$ markers no larger than $Q$, a root and at most one list node on average. Including the padding even $C/2$ times the original size suffices.

### Conventions in Lean

[FullCode.compileStrict](TreeThree/FullCode.lean) writes the leaf as the complete tree at index zero. Thus $D_j$ above has index $j-1$. [FullSize.fit](TreeThree/FullSize.lean) uses the slightly larger $D_{h+1}$ for domination. A single unary parent suffices for separation. The core strictly exceeds each child of $Q$ in size, so the padded code cannot enter $Q$ even at aligned roots. Conversely the branching root of $Q$ must pass the unary parent and the core misses $Q$ by rank. [StarHigh.make](TreeThree/StarHighKit.lean) also checks the smaller fee $d|Q|+4$, at most $2^{300t}$ at the actual input.

## Funding the replay with just two spare vertices

Both exchanges use [one shared preliminary play](StarOpening.md#one-preliminary-play-suffices) in Lean. For clarity the original separate constructions are preserved here.

Let $X$ add a unary parent. Let $g(W)$ add $d+1$ leaves to the root of $W$. This reflects embeddings by common-leaf cancellation at aligned roots. If the root dives, $W$ enters a child of the original target or a leaf, which also suffices. When $W$ is of degree at most three, $g(W)$ contains $A$ and avoids $XA$ because no proper subtree contains $A$.

1. Start with $(XA,XA,A)$ and $(XXA,A,A)$, each costing $3m+2$. Only one arm of the second can take $XA$.
2. Play $(XA,A,g(W))$ for a three-leaf star and then the binary comb play [Layers.blocks](TreeThree/Layers.lean) with parameters $0,2,5$. The allowance for $W$ starts at four. The star misses all combs. The comb play alone has $2\cdot16-5=27$ moves. No arm accepts $XXA$ and only one accepts $XA$.
3. Play $(A,A,g(U))$ for the binary comb play with parameters $0,3,13$. There is more than enough room to start. No arm accepts $XA$. In each row, cancellation of the unchanged arms leaves the comparison of the grafts.

This gives more than $2^{1000t}$ moves. Indeed the first comb layer of step 3 finishes at $\mathrm{ack}(4,7)+5$, [the tower at index nine plus two](TreeThree/Bound.lean) with base convention $\mathrm{tower}(0)=2$. The later layers advance the allowance. Subtracting 13 still leaves the claimed length.

If any of the first $t$ moves has an arm of degree at most $d$, use that arm for $B$ in [the mixed replay](OneArm.md). The original suffix starts at $s\le h$. Use the padded code alone as tag in case 1, dropping the leaf fork of OneArm, $Q$ in case 2, and keep $A$ in the two guard forks. Every preliminary arm contains $A$, so it misses both tags. The same argument forces both guards to take guards and forbids comparisons across cases. At original allowance $r=s+i$, case 1 costs at most $Cr+2m+2+2C$. Case 2 costs at most $4r+|Q|+2m+5+2C$. The first copies fit because $C(h+2)+|Q|+2m+5<2^{1000t}$. Each group earns the next $C$ units. This contradicts optimality. Insertion after $t$ moves proves the membership assertion.

## Splitting the two spare vertices

The [full-cost theorem](TreeThree/SecondThird.lean) leaves either $(A,A,B)$ with $|B|=m+2$, or $(A,I,J)$ with $|I|=|J|=m+1$. Here is a second argument excluding the first possibility, independent of the rank code.

Write $E$ for the star of size $m+1$, and $H(W)$ for a root on $m-2$ leaves and $W$. This costs $m-1+|W|$ and reflects comparisons for $W$ of degree less than $m-1$ by alignment and cancellation. It contains $A$ but neither $XA$ nor $E$ when $W$ has degree at most three.

* Begin with $(A,XA,XA)$ and $(A,XA,E)$. Only one arm of the second can take $XA$.
* Play $(A,XA,H(W))$ for a three-leaf star, a two-leaf star with a unary parent, a two-leaf star, then paths of sizes seven down to two. These nine moves fit from allowance four for $W$. Now neither earlier triple can enter.
* Play $(A,E,H(W))$ for 128 distinct binary combs of size 13. Compositions of 12 into ones and twos give 233 such trees by adding a unary parent or a fork with a leaf, respectively, to a single leaf. The operations are recovered by root degree. The available size for $W$ starts at 13.
* Play $(A,H(P_2),H(W))$ with $P_2$ a two-vertex path, for $2^{50}$ distinct size-101 binary combs. Each of 50 choices adds two unary parents or one fork with a leaf.

The third row lacks $XA$, and the fourth lacks both $XA$ and $E$. Common arms cancel within rows. Each preliminary triple has three high arms and at least two arms larger than $A$. The length exceeds $3m+4$.

Replay the suffix after a proposed $(A,A,B)$ once, in the original order.

* If some arm misses $A$, keep it and apply $F_A$ to both others. Added cost is $2m+2$.
* Otherwise every arm avoids $B$. Use $(A,A,R)$ with $R$ the root on $B$ and all three original arms. Added cost is $3m+3$.

No preliminary move enters either type. The types miss each other by the same two tests. Within the first, both forks must take forks. Within the second, $R$ must take $R'$. It cannot dive into $B$ by size or into the original arms by avoidance of $B$. The marker takes the marker and the original arms compare. This gives a longer play since the new prefix pays for the overhead and the single discarded move.

Every high tree of size $m+1$ is one of $E,XA,H(P_2)$. Indeed, either there is a vertex with $m$ children or exactly one vertex is left over from the star of degree $m-1$. It can lie above its centre or below a child. Thus the two arguments together leave just **six unordered possibilities**, one $A$ and a pair chosen with repetition from these three trees. This includes the balanced star opening proposed at the [two-step cap](Shadow.md). The [last exchange](StarOpening.md) eliminates five of the six. [StarChoice.extension](TreeThree/StarChoice.lean) proves the required alternative by embedding either nonstar growth in one common height-three tree.
