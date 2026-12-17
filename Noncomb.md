# Separating binary noncombs from trees of larger degree

[BinarySplit.exchange](TreeThree/BinarySplit.lean) verifies the exchange
theorem below in Lean, building on the binary construction in
[Barstein, §6.1](https://hexagonmath.org/pdf/2612.03285v1#page=11).
This note gives the mathematical argument. The formal proof uses a
slightly different route for the first step, detailed below.

Write \(S\preceq T\) for an injective map preserving binary meets, with
the root allowed to move. All trees here are finite, nonempty, unordered,
rooted, and of one colour. Write \(P(t,D)\) for the maximum length of a
bad sequence in \(D\), starting with size budget \(t\) and increasing
the budget by one per turn. A bad sequence admits no embedding from an
earlier term into a later one. Endpoints name the next free turn.

Let \(N\) be the noncombs. Put \(A=\{T:\text{some vertex has at least
three children}\}\) and let \(B\) be the binary noncombs. Here binary means
at most two children everywhere. Then \(N=A\sqcup B\). A binary tree is
in \(B\) exactly when some vertex has two children that are both nonleaves.
The class of combs and the class of binary trees are each downward closed.

**Exchange theorem.** For \(s\ge 2^{999}\), set \(t=s+P(s,A)\).
Then

\[
                  s+P(s,N)=t+P(t,B).
\]

Thus the one-colour noncomb stage in Barstein §8, at \(s=W\), separates
into two games. This leaves both maxima unevaluated. The proof gives a
restriction on the optimizing histories that is independent of any search.

## The formal proof

Start with an optimal unrestricted one-colour play. If its first binary
tree is a comb, [GlobalComb.affordable](src/GlobalComb.lean) already
bounds every later nonbinary move. Otherwise the existing unrestricted
binary replay applies directly. The proof of [BinHits.hit](TreeThree/BinHits.lean)
can therefore use that replay without having to verify that its output
consists of noncombs.

[BinHeight.denseStar](TreeThree/BinHeight.lean) forces one of the three
patterns below in any nonbinary suffix tree with a tall enough compressed
description. [BinBound.bound](TreeThree/BinBound.lean) combines the
result with two bounds from the prefix. For convenience the formal
estimate uses \(v'=6h+10\) and \(Z=(2v'+1)^{v'+1}\). This looser bound
still fits the budget in [BinWarm.warm](TreeThree/BinWarm.lean).
[BinReplay.replay](TreeThree/BinReplay.lean) and [BinPay.affordableAt](TreeThree/BinPay.lean)
give the contradiction for an oversized nonbinary survivor. The
result [BinarySplit.unrestricted](TreeThree/BinarySplit.lean) separates
nonbinary and binary moves in the unrestricted game.

To obtain the same conclusion inside the noncombs, append an optimal
comb play to any optimal noncomb history. No noncomb embeds in a comb.
Barstein's comb exchange theorem implies that the concatenation is
optimal in the unrestricted game. Hence the first binary turn of the
noncomb history has the same bound on all its later nonbinary moves.
This proves the required exchange.

## 1. What the prefix must hit

Take a longest play from \(s\) in \(N\). It has a first binary tree \(p\),
since otherwise the five-vertex binary tree with two two-edge arms could
be appended. Write \(h\) for its turn and \(\pi\) for the preceding
prefix. Then \(5\le |p|\le h\), and all terms of \(\pi\) belong to \(A\).
Call a tree available if no term of \(\pi\) embeds in it. Put
\(E_0(x)=x,\ E_{i+1}(x)=2^{E_i(x)}\).

**Claim.** Suppose a family of trees in \(A\) is indexed by
\(1\le x\le y\le z\), has size at most \(2^{16}(1+x+y+z)\), and an
embedding implies coordinatewise comparison of the indices. Some term of
\(\pi\) embeds in some family member.

If the entire family were available, play it from \(h\) past \(E_{12}(h)\)
by Barstein Lemma 6.1. Let \(q=(h+2)^{8h}\). Every later term \(T\) after
\(p\) avoids \(p\), so Barstein Lemma 6.2 provides a binary code
\(\Phi_p(T)\) of size at most \(q|T|\) with branching root. Embedding
between codes implies embedding between the original terms.

There is one extra point in applying that lemma inside \(N\). The codes
must be noncombs. In the proof of Lemma 6.2 the outer list has a
terminator which is a complete binary tree of height
\((6|p|-5)+3\) in edges. In particular it contains the complete binary
tree of height two and hence the five-vertex obstruction above. Unary
stems added to a code preserve this property.

Replay the term at \(h+1+i\) by its code preceded successively by
\(q-1,q-2,\ldots,0\) unary vertices. Each block fits from turn
\(q(h+2+i)\), and \(q(h+2)<E_{12}(h)\). Within each block sizes strictly
decrease. Between blocks the branching root of the source code cannot
land on a unary stem, so comparison would reflect to the old suffix.
All terms preceding this replay are nonbinary. This alternative has a
strictly later endpoint even when the old suffix was empty, proving the
claim. In particular the first binary term cannot occur at \(h=s\).

## 2. Available nonbinary trees have a finite description

Write \([X_1,\ldots,X_k]\) for a new root with the indicated children,
\(U^i X\) for \(i\) unary vertices above \(X\), and \(S\) for the
three-leaf star. Let \(C(x,y,z)\) be a two-fork comb with successive
unary runs \(x,y,z\). It has size \(5+x+y+z\).

**Branching height.** Every root-to-leaf path of an available tree in
\(A\) contains at most \(6h+4\) branching vertices. This conclusion
requires availability. Avoiding \(p\) alone would allow arbitrarily long
combs with a single extra side leaf at a fork, because such trees still
avoid the five-vertex binary obstruction.

To prove the bound, use the following three families in the claim.

1. Take \(C(x,y,z)\) with its final spine leaf replaced by \(S\).
2. Take a ternary root with two leaves and \(C(x,y,z)\) as its third arm.
3. Take \([S,C(x,y,z)]\).

Their sizes are at most \(10+x+y+z\). Within each family the number of
branching vertices is constant. An embedding therefore matches all
branching vertices bijectively, in ancestral order, and the unique ternary
vertex must match itself. In the third family the two arms are thereby
distinguished. The two comb forks and the unary stretches before, between
and after them force the three coordinate inequalities. At the last fork
a run of length zero imposes no constraint.

For each family the claim implies that some prefix term embeds in its
member at \((h,h,h)\). Indeed the embedding uses at most \(h\) vertices.
On each variable unary run retain used positions in order, increasing
shorter runs if needed. All fixed vertices and separation of branches
are unchanged. Consequently none of the three equal-parameter members
can embed in an available tree.

Suppose a path to a leaf \(e\) has at least \(6h+5\) branching vertices.
Choose any vertex \(w\) with at least three children. Put \(v=w\) when
\(w\) is on the path, and \(v=w\wedge e\) otherwise. At least \(3h+2\)
branching vertices on the path are strictly above \(v\) or at least
that many are strictly below it. Such an ordered segment can carry
\(h\) unary steps, a fork, \(h\) unary steps, a fork and \(h\) unary
steps. Each selected fork uses one off-path child, and at every unary
step all extra children may be ignored.

If the segment is above \(v\), continue to the star at \(w\), obtaining
family 1. If below \(v=w\), use two side children of \(w\), obtaining
family 2. In the remaining case \(v\) separates the star at \(w\)
from the path to \(e\), giving family 3. Each case contradicts availability.

**Large children.** At every vertex there are fewer than \(2h\) child
subtrees of size at least three. As in Barstein §6.1, take \(Q\) to
be either a three-vertex chain or a cherry. Use a root with \(3+x\)
copies of \(Q\), \(y-x\) two-vertex arms and \(z-y\) leaves. The root
must match by degree. Counting three-vertex arms, nonleaf arms and all
arms forces coordinatewise comparison. Thus the claim applies. A
prefix term entering such a fan uses at most \(h\) arms and hence
already enters a root with \(h\) copies of \(Q\). No vertex of an
available tree can have \(h\) child subtrees containing this \(Q\).
Every child subtree of size at least three contains one of the two
choices, proving the bound.

**Coordinates.** Compress the maximal initial unary run at each recursive
call. At its base record the length of the run and the numbers of leaf
and two-vertex child subtrees. Recurse on the remaining children in an
arbitrary fixed order. Each descent passes a branching vertex. The two
bounds give at most \(Z=(2h+1)^{6h+6}\) records, including the initial
one. Encode the ordered record shape by a balanced parenthesis word,
giving fewer than \(K=4^{Z+1}\) tags. Record slots in preorder, padding
with zeros to dimension \(D=3Z\). Their sum is at most the original
size. For equal tags, coordinatewise increase implies embedding by
matching the fixed record structure and extending unary runs and arm
collections.

If the tag is \(i<K\) and the slots are \(a\), let \(L(T)\) be the
comb with runs \((i,K-1-i,a)\). It has exactly \(D+1\) forks. Between
such combs, embedding requires coordinatewise comparison, so forces tag
equality and an embedding of the original trees. Its size is at most
\(|T|+K+2D+2\).

## 3. A binary replay that separates the two types

All binary suffix terms \(X\) avoid \(p\). All nonbinary suffix terms
\(T\) admit the description above. Encode them respectively by

\[
     R(X)=U^2[p,X],\qquad H(T)=[[p,p],L(T)].
\]

Here \(U^2[p,X]\) means a unary stem above the binary join. Each code
is a binary noncomb since it contains \(p\). Say a vertex supports
\(p\) when the descendant subtree rooted there admits \(p\). We count
depth from zero at the root.

* In \(R(X)\) every supporting vertex is on one chain, ending at the
  root of the copy of \(p\) at depth three. No proper subtree of that
  copy admits \(p\), by size. In \(H(T)\) the two copies support \(p\)
  at incomparable vertices, and no vertex below depth two supports
  \(p\), since \(p\) cannot embed in a comb. Thus neither type can
  embed in the other. Supporting vertices map to supporting vertices,
  incomparability is preserved, and depth cannot decrease.
* An embedding \(R(X)\preceq R(Y)\) matches the join roots. The join
  cannot land on a stem, inside the copy of \(p\) by size, or inside
  \(Y\) by avoidance. Its \(p\)-arm must enter the target \(p\)-arm,
  leaving \(X\preceq Y\).
* For \(H(T)\preceq H(V)\), the source is larger than the fixed
  \([p,p]\) arm and cannot enter the comb arm. At the matched roots,
  \([p,p]\) cannot enter a comb, forcing \(L(T)\preceq L(V)\)
  and hence \(T\preceq V\).

This replay costs at most the original size plus the uniform overhead
\(M=2h+K+2D+4\). It needs no stretching of the suffix.

## 4. Paying the overhead and exchanging

Suppose a nonbinary suffix term has size greater than \(h\). It contains
\(S\). Keep an image of \(S\) and prune to it one vertex at a time.
For instance delete an unused vertex of greatest depth that has at most
one child, contracting the edge when needed. If no such vertex exists,
a deepest unused vertex has at least two children in the image, forcing
their meet to be in the image. This is a contradiction. Every pruned
tree remains available and nonbinary. Play the prunings of sizes
\(h,h-1,\ldots,4\) instead of the old cut and suffix. This reaches
turn \(2h-3\).

Now play the binary family
\[
                        [U^4p,C(x,y,z)]
\]
with arbitrary nonnegative coordinates. Its cost is
\(c+x+y+z\) with \(c=|p|+10\). Roots must match, since the source
exceeds the fixed arm in size and cannot enter the comb. The arms must
match by the presence of \(p\), giving ordinary coordinatewise order.
Every member supports \(p\) at depth five. It therefore cannot enter
either replay type.

At turn \(2h-3\) the available coordinate sum is \(d=2h-3-c\ge h-13\).
By the attaining triple construction of Barstein Lemma 3.4, the next
turn can reach \(c-3+b_{d+1}\), with \(b_0=2\) and \(b_{i+1}=2^{b_i}\).
This is larger than \(h+1+M\). For explicit bounds,
\(Z\le 2^{10h^2}\le E_2(h)\), so \(K,D\le E_4(h)\) and
\(h+1+M<E_6(h)\). Also \(b_{h-24}\ge2^{h-23}\ge h\), whence
\(b_{h-12}\ge E_{12}(h)\). These loose inequalities hold throughout
the stated range of \(h\).

Replay the entire old suffix after this family, now using the codes in
§3. All play before the family was nonbinary. The depth test excludes
comparisons from the family, and reflection excludes forward comparisons
within the replay. Each replacement fits its turn, producing a strictly
later endpoint than the supposed optimum.

Thus every later nonbinary term costs at most \(h\). Move all those
terms, in order, immediately before the first binary term. Binary terms
move weakly later. Nonbinary trees cannot embed in binary trees, so
this is legal. The endpoint is bounded by \(t+P(t,B)\), by taking
the longest possible nonbinary prefix and using monotonicity of the
binary endpoint in its starting turn. Conversely concatenate attaining
plays in \(A\) and \(B\) in that order. This proves the exchange.
