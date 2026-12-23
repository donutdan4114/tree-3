# Opening reductions for the height game

[Opening.lean](TreeThree/Opening.lean) verifies the reduction to 18 pairs
for \(W\) and \(u\), including all under-budget moves in the proof of
coverage. [OpeningLift.lean](TreeThree/OpeningLift.lean) proves that any
of these pairs maximizing \(W\) also attains the endpoints \(v,u,h\)
and the full TREE(3) length. Thus opening comparisons for \(W\) suffice
to select an optimal opening in all these problems. The intermediate reductions to 15 and 9 below are paper arguments. Lean now reaches the [two pairs](WOpening.md) by a different route through [ten](TreeThree/OpeningHC.lean) and [five](TreeThree/OpeningFive.lean). See [OpeningTwo.exactTwo](TreeThree/OpeningTwo.lean) for the remaining maxima.

Write \(S\preceq T\) for an injection preserving labels and binary meets.
The root may move. A play from turn \(t\) uses at most \(t+j\) vertices at
offset \(j\), starting at zero. No earlier move embeds in a later one.
Write \(P_t(D)\) for the maximum length of a play in \(D\).
All families are taken up to isomorphism. Maxima exist by finite branching
and Kruskal's theorem. See [Friedman's definition](https://fomarchive.ugent.be/2006-March/010279.html)
and [Barstein, §§2 and 8](https://hexagonmath.org/pdf/2612.03285v1).

After the singleton on turn 1, name the remaining colours 0 and 1. Let
\(D\) consist of all trees containing 0, together with pure 1 trees whose
uncoloured shapes belong to \(B\). The same proof handles the following games.

| Choice of \(B\) | Endpoint \(2+P_2(D)\) |
|---|---|
| Empty | First colour reduction \(W\), given by MultiOrder.W 0 |
| Trees with a vertex having at least three children | Start of binary noncombs \(v\), given by BinarySplit.v 0 |
| Noncombs | Start of combs \(u\), given by TREEn.u 0 |
| Complement of combs with at most two forks | Height \(h(3)\), given by TREEn.w 0 |

All four choices are upward closed under embedding and contain no shape
on at most three vertices. In particular the corresponding \(D\) is
upward closed. Write \(D[p,q]\) for its members avoiding both patterns,
use strings for chains from root to leaf, and use \(a(b,c)\) for a fork.

## The reduced formula

For each choice of \(B\),

\[
  2+P_2(D)=4+\max_{(p,q)\text{ in the table}} P_4(D[p,q]).
\]

| Turn 2 \(p\) | Turn 3 alternatives \(q\) |
|---|---|
| 00 | 110, 101, 1(0,0), 0(1,1) |
| 01 | 000, 100, 110, 1(0,0), 1(0,1) |
| 10 | 000, 001, 011, 0(0,0), 0(0,1), 0(1,1) |

The 18 pairs certified in [Pairs.lean](TreeThree/Pairs.lean) are these
15 plus \((00,011)\), \((00,1(0,1))\) and \((01,0(0,0))\).

Every displayed pair is legal. Conversely, an optimum must spend the full
budget at turns 2 and 3. A smaller opening can be extended by one vertex
and preceded by that extension. On turn 3 each smaller available tree
extends within the same class by adding a leaf. After 00 add a 1. After
01 or 10 copy the colour of a leaf into a new child of that leaf.
In each case the new tree still contains 0. It cannot embed in the old
move by size, or in its suffix by transitivity. Listing chains and forks
now gives the table plus three extra cases, handled as follows.

**Replace (00,011) by (01,000).** In every subsequent tree the 0-vertices
are pairwise incomparable. Every strict descendant of a 0 is a 1-leaf,
since any deeper descendant gives 011. Recolour those leaves 0. This
preserves size and membership in \(D\), and the resulting 0-components
are stars or singletons, so both 01 and 000 are absent.

An embedding of transformed trees gives one of the originals. A source
0 with children maps to the centre of a target 0-star, since only centres
have 0-descendants. Its children map to the corresponding original 1-leaves.
If a source 0 that was originally a leaf maps to a recoloured leaf, lift
its image to the star centre. Each strict ancestor of the source leaf maps
to a 1 strictly above that centre. The meet with any incomparable vertex
also maps to a 1 strictly above the centre, so lifting keeps the two images
in distinct branches. Moved source leaves cannot themselves be meets
of two other vertices. Thus all meets, labels and injectivity are preserved.

**Replace (00,1(0,1)) by (00,1(0,0)).** Any 0 and 1 must be comparable,
since otherwise their meet has label 1 by avoidance of 00. If there are
at least two zeros, every 1 must be above all zeros. Thus these trees
consist of a chain of \(d\ge1\) ones followed by \(k\ge2\) sibling
0-leaves. Keep one such leaf and replace the other \(k-1\) by a single
chain of \(k-1\) ones attached to the same parent. Leave trees with at
most one zero unchanged. The new family avoids 00 and 1(0,0), and size
is unchanged.

To check reflection, between two changed trees the unique zero must map
to the unique zero, and the branching vertex to the branching vertex.
Hence both \(d\) and \(k\) can only increase, which gives the original
embedding. A changed tree cannot map into an unchanged tree, since its
0 and a 1 are incomparable. For an unchanged source with one zero mapping
into a changed target, that zero has to be a leaf. Every other vertex in
the source is above it, so the same chain fits in the original target.
An allowed pure 1 source cannot map into a changed target either. Its
1-vertices induce a chain, whose shape is outside \(B\). This proves
reflection for the second replacement.

**Identify (01,0(0,0)) with (01,000).** In both cases each maximal
0-component is an entire descendant subtree. In the first game it is
a chain and in the second it is a star, including the singleton. Replace
each component by its counterpart of the same size. This preserves and
reflects embedding. Indeed each source component must map inside one
target component and distinct source components go to distinct target
components, since their cross-meets are 1. Embeddability inside each
matched pair is exactly comparison of sizes for either shape. Keeping
the map on all 1-vertices and rechoosing each component map independently
preserves every meet outside the components, as the attachment branches
are unchanged. This proves the displayed formula.

## Nine branches suffice for the first colour reduction

For \(W\), every tree contains a 0. Six more rows of choices can be
eliminated. The following maps preserve size and reflect embeddings.

| Replace | By | Transformation |
|---|---|---|
| 01, 1(0,0) | 00, 1(0,0) | Mark the topmost 0 |
| 01, 1(0,1) | 00, 1(0,0) | Mark any 0 with no strict 0-ancestor |
| 10, 0(0,0) | 00, 1(0,0) | Mark the deepest 0 |
| 01, 100 | 00, 101 | Change pure 0 trees to a 0-root over 1s |
| 10, 011 | 00, 101 | Same pure case, and exchange colours in mixed trees |
| 10, 000 | 00, 110 | Change the root to 1 if a nonroot 0 exists |

In the first three rows recolour every vertex except the marked one 1.
The image contains exactly one 0, as required. An embedding must match
the marks. In row one all original zeros form a single rooted subtree,
so they are the weak descendants of the mark. In row two every 1 is
comparable to every 0. All ones are exactly the strict ancestors of
the mark, by avoidance of 01 and the choice of mark. In row three the
zeros form a chain from the root, exactly the weak ancestors of the
mark. Meet-preserving injections preserve and reflect ancestry. Thus
in all three rows the original colours are recovered on the image.

In rows four and five the transformed mixed trees have a 1-root with
all zeros at leaves. A transformed pure tree with at least two vertices
cannot embed in such a mixed tree, as its 0 has a descendant. A mixed
tree cannot embed in a transformed pure tree, as its 0 has an ancestor.
The singleton 0 embeds in every original target. Within either type,
reflection is immediate from the uniform colouring rule.

In row six the zeros are the root and some of its children. When a
nonroot 0 exists the new root is the only strict ancestor of any 0.
Thus an embedding between two changed trees matches the roots, and
a changed tree cannot embed into an unchanged tree. An unchanged
source embedding into a changed target maps its root to a nonroot 0,
so no image hits the recoloured vertex. This proves reflection.

These arguments use the presence of a 0. For example a pure 1 source
could embed after the target gained 1-vertices. The nine-branch formula
therefore applies to \(W\). The joint opening theorem extends the conclusion about
the choice of an optimizer to the other games without applying any of
these recolourings to pure 1 trees.

## Why the entire 00 row cannot be dropped by a uniform reflection

A tempting generalization of the first replacement recolours every
descendant of a 0. It fails on \(0(1,1)\) and \(0(1(1,1))\). After
recolouring, the fork embeds at the lower branching vertex. Originally
that vertex is 1 and the unique 0 is unary.

In fact **no size-nonincreasing map reflecting embeddings** sends the
whole 00 residual to either mixed residual. Up to each fixed size the
three residuals have equal cardinality. On a fixed underlying tree the
00-avoiding zero sets are antichains. Taking their descendant closures
or ancestor closures gives the 01-avoiding or 10-avoiding zero sets.
These bijections commute with isomorphisms and preserve the empty set.
A reflection would be injective on isomorphism classes and therefore
bijective at each size.

For each three-vertex member count the four-vertex members above it.

| Avoid | Three-vertex members in order | Corresponding counts | Sum |
|---|---|---|---|
| 00 | 1(0,0), 1(0,1), 0(1,1), 110, 101, 011 | 5, 8, 3, 6, 5, 4 | 31 |
| 01 | 0(0,0), 1(0,0), 1(0,1), 000, 100, 110 | 4, 5, 7, 4, 5, 6 | 31 |
| 10 | 0(0,0), 0(0,1), 0(1,1), 000, 001, 011 | 5, 7, 5, 6, 6, 5 | 34 |

One way to reproduce each count is to add a leaf at any vertex, subdivide
an edge, or add a root, trying both labels and discarding duplicates and
forbidden patterns. These exhaust four-vertex extensions because the
omitted vertex cannot branch in the spanning subtree of a meet-closed
image. Extra pure 1 trees contribute zero incidences.

Reflection requires the target incidence relation to pull back to a
subset of the source relation. For 10 there are too many incidences.
For 01 the sums agree, forcing the degree multisets to agree, which they
do not. This rules out that proof method. It leaves open the possibility
of a more flexible comparison of the optimal lengths.

## Exact pruning after the opening

Maintain the minimal forbidden patterns from the played prefix, discarding
a pattern when a smaller forbidden pattern embeds into it. This does not
change the available family. For each affordable tree \(x\), test its
one-vertex extensions for availability. If any proper extension is
available, a one-vertex extension is available. Indeed take a meet-closed
image of \(x\) inside the extension and add a missing vertex of least depth.
Every new meet is either that vertex or a strict ancestor already present.
Membership in \(D\) follows by upward closure, and all previous patterns
remain absent by transitivity.

* If an affordable tree has no available extension, play it immediately.
  It cannot embed into any distinct available tree. Move its occurrence
  to the front of an optimum, delaying the moves before it by one turn.
  If it were missing, prepending it would improve the optimum. Repeat
  this step whenever possible.
* Otherwise branch only over full-budget trees. Any smaller choice can
  be preceded by an available extension, increasing the length.

These steps give an exact recursion. They do not evaluate the fifteen
remaining maxima. The mixed rows admit a useful representation for further
work. After 01, pure 0 subtrees hang below a connected upper tree of 1s,
which may be empty. After 10 the roles reverse. A further forbidden chain
excludes a particular subsequence of colours on every path. A forbidden
fork instead limits which child branches can carry its two leaf colours.
For example, after 01 and 1(0,0), all zeros occupy at most one pure
0-component, while the upper tree of 1s can still have arbitrary shape.

Run `python3 check_opening.py` to check the incidence table by enumerating unordered rooted trees up to isomorphism. The script tests label equality, injective matching of child branches and descent into a single target branch.
