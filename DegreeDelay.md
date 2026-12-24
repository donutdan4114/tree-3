# A compulsory family in the uncapped Three game

**Paper argument, 24 December 2026 UTC. No Lean verification yet.** Use the exact Three conventions in [Counting](Counting.md). Every arm is an unordered unlabelled rooted tree on at least three vertices. Match the arms bijectively using injective meet-preserving embeddings with movable roots. The allowance on move i from zero is t+i. Let degree mean the number of immediate children, and let the degree of a triple be the maximum over all vertices of all arms. It is monotone under these embeddings because distinct child directions remain distinct.

For t≥512 put q=⌊t/32⌋, P=2^q and d=⌊t/4⌋.

* Every one of the first P moves of every longest play has degree **greater than d**.
* Consequently **every triple of degree at most d and cost at most t+P occurs** in every longest play. In particular this forces all triples of paths at the next allowance, and rules out any all-path opening.

The estimates are deliberately loose. In the proof, d may be any integer between 2 and ⌊t/4⌋. The argument also works whenever d≥2, P≥1, h=t+P, x=t−3d−15≥3 and, with C=4(d+1)²h,

    2^x > P+1,     t+2^x ≥ C(h+2)+2(d+4).

This allows d closer to t/3 by reducing P. It does not identify the opening.

See the [Lean result for binary arms](BinaryDelay.md), the [stronger draft for one small-degree arm](Balance.md) and [prior work](PRIOR_ART.md#compulsory-triples).

## The encoding needed for paths alone

If a move of cost at most h consists of three paths, then each later triple has some arm of height at most h (in vertices). Otherwise each arm contains even the h-vertex path. There is a linear-size representation of trees of height at most h by bounded-degree trees reflecting the required embeddings.

Let B₀ be a leaf and Bᵢ₊₁ a root with children Bᵢ and two leaves. At each node with remaining height budget i≥1 encode its children at i−1, in any order, as the successive side subtrees of a binary right spine terminating in Bᵢ. For a childless node, the entire code is Bᵢ. Every code contains Bᵢ and misses Bᵢ₊₁ since ternary branchings in the code occur only in the markers. At a comparison between two such codes with the same i, a source with nonempty spine cannot enter a side subtree or the terminal marker. The continuation containing Bᵢ must match a continuation. Hence successive source side trees enter distinct successive target side trees, giving the desired reflection by induction. The empty spine reflects the leaf, which enters every tree. Each original node contributes at most 1+3h marker vertices, and each original edge contributes one spine vertex. Each encoded arm has at least three vertices. The replay below applies with d=2, including its four-child star guard.

## Extending from paths to all degree-bounded triples

Let D₁ be a leaf and Dᵢ₊₁ a root with d copies of Dᵢ. Every degree-at-most-d tree of height at most h fits D_h by child matching. Thus after a degree-at-most-d move costing at most h, each subsequent triple has some arm avoiding D_h. This arm may have unbounded height or degree.

Define its rank as the greatest i for which Dᵢ enters it. The rank is monotone. At a root of rank at most i, at most d−1 children have rank i and every other child has rank at most i−1. Otherwise the root itself witnesses Dᵢ₊₁.

We now give a different encoding Eᵢ for arbitrary trees of rank at most i. It uses linear markers B₀ a leaf, Bⱼ₊₁ a root with one Bⱼ and d leaves. These have degree d+1 and size 1+(d+1)j. All nonmarker nodes of the code have degree at most d. Encode a node of budget i≥1 as a new root with exactly d children.

1. Use d−1 slots for its children of rank i, recursively encoded with budget i. Fill unused slots with B₂ᵢ. Recursion is on smaller input trees.
2. Use the last slot for all remaining children, of rank at most i−1. In any order, put their Eᵢ₋₁ codes as side subtrees along a binary right spine ending at B₂ᵢ₋₁. An empty stack is that marker alone. At i=1 the stack is necessarily empty.

Every Eᵢ code contains and strictly exceeds B₂ᵢ in size. This follows inductively since d−1≥1. It avoids B₂ᵢ₊₁ since all degree-(d+1) nodes are inside markers of index at most 2i. The stack contains B₂ᵢ₋₁ and avoids B₂ᵢ by the same argument. Every side code in the stack misses B₂ᵢ₋₁.

At an embedding of Eᵢ codes, the source root cannot dive into the target stack or a vacant slot, by the marker and size properties. A dive into a real continuation gives the desired original embedding by induction on the target tree and transitivity. If roots align, all d−1 continuation slots must enter continuation slots, since they contain B₂ᵢ. Real continuations must enter real ones by size. This forces stack into stack. A nonempty stack cannot enter a side code, which misses B₂ᵢ₋₁, or the terminal marker, which is too small. Each source spine node must therefore meet a target spine node, and its continuation must enter the target continuation since it contains B₂ᵢ₋₁. This matches separate source side subtrees into distinct target side subtrees. Applying induction to all real continuations and side pairs yields an injection of original children respecting embeddings. Matching the original roots finishes the reflection.

Every encoded tree has degree at most d+1 and size at least three. Its size is at most C times the original size. Indeed every node contributes one new root, at most d markers of sizes at most 1+2h(d+1), and each edge contributes at most one binary spine node. This fits C=4(d+1)²h.

## Paying for a replay

Let A be the star with d+2 leaves, size d+3. Write F(U) for a root with children A,U. This fork costs |U|+d+4. Use the fork cancellation theorem GuardPair.cancel. If a fork enters another fork with any number of unary parents above it, the branching root must dive through those parents. Thus matching two padded forks, with any different numbers of unary parents, implies matching the two original payloads.

First play triples F(leaf),F(leaf),F(W) as W runs through a longest weak game starting at x+1. The allowance holds because the added cost is 3d+14. A matching reflects to W≤W′ by fork cancellation, even if W goes to a leaf. This lead has length L=w(x)≥2^x by Spine.weakExp. Its arms all contain A, so no lead triple can enter a later triple with one degree-at-most-(d+1) arm.

Suppose an optimum of length M uses a degree-at-most-d move after p<P previous moves. We know M≥L>P+1. Discard the first p+1 moves and replay the remaining suffix after the lead. For each suffix triple choose an arm T avoiding D_h, and call the other two arms U,V. Replace it by the C moves

    E_h(T), unary^j F(U), unary^j F(V)      for j=C−1,C−2,...,0.

For the path-only version, use the height encoding instead. Within a group, total sizes strictly decrease. A match between different groups must send both forks to forks, since A cannot enter the coded arm. The codes and fork payloads therefore compare, contradicting badness of the given suffix. All arms have size at least three.

The suffix move of zero-based index i originally cost at most t+p+1+i≤h+i. Its first copy costs at most C(h+i)+2(C−1)+2(d+4), within the available t+L+Ci. The remaining copies are cheaper. Thus the new play has length L+C(M−p−1)>M, a contradiction.

For the displayed numerical choices, q≥16, t≤32q+31<P by elementary induction. Thus h<2P, d+4≤P, C≤8P³, and C(h+2)+2(d+4)≤32P⁴. Also x≥8q−15≥4q+5, so 2^x≥32P⁴.

Finally, no triple of degree at most d can contain a move of degree larger than d. Every such triple up to cost t+P remains live after the first P moves. The remaining play is optimal from that prefix. Initial affordability by insertion forces the occurrence of every one of these shapes. The argument is uncapped because the copied moves need their full growing allowances.
