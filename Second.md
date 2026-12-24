# One selected layer determines the first two moves

For the actual uncapped Three input, the first triple is [forced](StarOpening.md). Starting with [six candidates](CubeDelay.md#six-possibilities-for-turn-844424930131973) and [three fixed questions](AfterStars.md#three-fixed-questions-on-six-rows), [two exchanges](TwoRows.md) leave two candidates and one open question. [The third blocker](Elongated.md) settles it in favour of three elongated stars. [Lean checks both directions](TreeThree/TwoRows.lean). The general recovery results below still apply.

**Main results verified in Lean, 24 December 2026 UTC.** In the [two residual games](Counting.md), the ordered first two shapes of every longest play are determined by the shapes used two sizes above the starting allowance. See [the general proof including minimum starts](TreeThree/SecondMin.lean), [the formula for the missing shapes](TreeThree/SecondShadow.lean) and [the actual start](TreeThree/SecondActual.lean). The arguments below describe the ideas. The Lean proof handles the smallest starts [by exchange](TreeThree/SecondMinSwap.lean).

[The third move](TreeThree/SecondThird.lean) must also use its entire allowance. Otherwise it would be ready one turn early and would coincide with the second move, which is forbidden. This stays true if any subset of the shapes above the third allowance is excluded. At the actual uncapped start of Three, a [separate argument](StarOpening.md) now forces the first shape. The second and third are unresolved.

## Claim

Take Three at t≥10 or Pair at t≥8. Write b=9 for Three and b=7 for Pair. The final section handles the minimum allowances separately. This includes Three at **844424930131967**. Work with unordered shapes. Write A≤B for an arm matching by injective lowest-common-ancestor preserving embeddings. Roots may move. Comparable shapes at equal cost are equal. Earlier shapes cannot embed in later shapes, and the allowance increases by one per move.

For a longest play let D be the set of all selected shapes of cost t+2, wherever they occur. Write X,Y for the first two shapes in order. For an eligible shape Z write E(Z) for all its eligible extensions of cost one greater. The shadow of D consists of its eligible cost-(t+1) predecessors. Then

1. X costs t and Y costs t+1.
2. X is the unique cost-t shape that embeds into no member of D.
3. The complement of the shadow of D among cost-(t+1) shapes is the disjoint union E(X) ∪ {Y}. The selected layer at t+2 determines the ordered pair (X,Y), and conversely.
4. Define p(k) as the number of selected shapes whose selected superobjects, including the shapes themselves, all cost at most k. Then **p(t+1)=2**. Its two members are exactly X and Y.

Thus the relevant layer at the actual allowance costs **844424930131969**. The claim leaves open which layers occur in longest plays. It does not assert that all such plays begin with the same pair.

## Basic facts

Every live shape affordable at the beginning of a longest continuation is selected in that continuation. In particular this applies after X, with eligibility restricted to shapes avoiding X. For any selected ready shape Z, meaning that every selected superobject is already affordable, an eligible shape of cost one above the allowance is absent exactly when it contains Z. These are [Maxed.initial](TreeThree/Insertion.lean) and [Maxed.omittedNext](TreeThree/TagPeakLayer.lean). Every longest continuation is insertion-maximal. Its first shape is ready.

The first move costs t by [TagPeak.full](TreeThree/TagPeakFirst.lean). A cheaper one has an affordable strict extension which could be inserted before it. Several distinct shapes of cost t exist and are all selected, so there is a second move.

Write U(T) for placing a unary root above T and L(T) for adding a leaf at its root. For |T|≥3 they are distinct. If A of size at least three has branching root and fits U(T), it already fits T. If A has unary root and fits L(T), it already fits T, since the child's image cannot lie inside the new leaf. Thus any such A avoiding T avoids at least one of the two extensions. The choice depends only on whether A branches at its root. See [RayExtend](TreeThree/RayExtend.lean).

An image omitting only one vertex omits a leaf or unary vertex. A branching vertex is the meet of two retained children. Deleting a unary vertex splices its edge. Hence for |S|=|T|

* If S≤U(T) and S≠T, the initial unary run of S is strictly longer than that of T. Deleting a vertex in the enlarged initial run gives T. If T is a path, all deletions give T. Otherwise the first branching vertex is retained.
* If S≤L(T) and S≠T, the root degree of S is strictly larger than that of T. Deleting any root leaf gives T, and every other legal deletion retains the enlarged degree.

These two observations already occur in [ProfileResearch §3](ProfileResearch.md). Here the difficulty is that matching may permute or repeat arms.

## A single blocking arm after the opening

Let Q consist of two arms, both of size at most n. Let X have cost |Q|+n−1, where |Q| means total size. Consider replacing the third arm by any tree R. Call an occurrence a of an arm of X exposed if the other two arms of X can be matched into Q.

If there is no exposed occurrence, X cannot enter Q∪{R} for any R. Otherwise choose an exposed occurrence a of minimum size. Then

    X ≤ Q∪{R}  if and only if  a ≤ R.

Fix a witnessing matching of X minus a to Q. Its total unused size is |a|−n+1, so |a|≥n−1. If |a|=n−1, both matched pairs are exact. Otherwise |a|≥n. For each slot W in Q containing a we have |a|≤|W|≤n. The source arm mapped to W is itself exposed, since a could replace it there. Its size is at least |a| by minimality, hence equal to |W| and the match is exact. This argument also covers |a|>n, when there are no such slots.

In both cases the number of arms containing a in X is exactly one more than that number in Q. Count occurrences even for identical shapes. A matching can only increase this count, forcing a≤R. Conversely a≤R suffices by exposure.

## Uniqueness among the full-cost ready moves after X

Set s=t+1. A live shape Z of cost s can be written Q∪{T} with a largest arm T, |T|=n. In either game n≥3. If an exposed blocking arm exists, it fails to enter T since Z is live. A singleton enters T, so this blocker has size at least three. By the previous two sections one of the two extensions replacing T by U(T) or L(T) remains live. If there is no blocker both remain live.

Suppose Z and W are two live cost-s shapes having identical sets of live cost-(s+1) extensions. A surviving largest-arm extension of Z contains W. Its enlarged arm must receive an arm of W of size at least n, since the total matching slack is one. Applying the reverse argument to a surviving extension of W shows that the maximum arm sizes are equal. Consequently the entire slack lies at the enlarged arm in the first matching. The unchanged arms match exactly, so W=Q∪{S} with |S|=n.

The exposed minimum for X depends only on Q. If it exists, it does not embed in either T or S. Thus the same operation, U or L, produces a live extension for both. When no blocker exists choose U. Write this operation as V. The identical live upper sets give

    Q∪{S} ≤ Q∪{V(T)},     Q∪{T} ≤ Q∪{V(S)}.

Counting arms containing S in the first matching forces S≤V(T). The second gives T≤V(S). Unless S=T these two assertions would strictly increase the initial unary run in both directions for U, or the root degree in both directions for L. Therefore Z=W.

All selected ready shapes in the suffix have identical live upper sets at s+1 by the insertion fact. Thus at most one of them has cost s. This conclusion also works at the minimum allowances.

## Two surviving extensions of a cost-t shape other than X

Here is a short proof specific to the actual initial allowance. Since t≡2 mod 3, every cost-t triple Z has a largest arm T and a strictly smaller nonsingleton arm B. Write n=|T|. If X has an arm larger than n, extending B by U or L gives two live shapes. Otherwise try U and L at T. If either is blocked, X is obtained from Z by replacing T with a different size-n arm a. Indeed the matching into the enlarged triple must spend its sole unit of slack on the enlarged arm. At least one T extension then avoids a in the enlarged slot, leaving the total count of arms containing a one below the count in X. At least one B extension does so too, since |B|+1≤n and the two extensions are different. The resulting two live triples have different maximum arm sizes.

A more general proof suggested during internal review works in both games above their minimum allowance. In that case a maximum arm T of Z has size n≥4. We need two single-tree facts from [ProfileResearch §3](ProfileResearch.md). Here are details.

* Every tree with at least three vertices has at least three distinct one-vertex extensions. Use U and L. At a branching root, elongating a leaf leaves the degree unchanged, giving a third root degree. For a unary root U(B) a third choice is U(L(B)), since B has at least two vertices.
* For unequal T,a of common size n≥4, at least two extensions of T avoid a. If a has unary root, one is L(T). For branching T elongate a leaf in a smallest child subtree. Every resulting child has size at most n−2, since the original smallest size is at most floor((n−1)/2), and a unary a cannot enter. For unary T=U(B) and a=U(C) choose U(B') with B' one of U(B), L(B) avoiding C. An embedding of a requires C≤B' even if its root moves.
* If a branches, U(T) works. For branching T use L(T) if possible. If it contains a, the root degree of a is strictly larger than that of T. Elongating a leaf in a smallest child subtree again works, since a cannot fit below the root and cannot match that root. For unary T=U(B) choose an extension B' of B different from both T and a. Then U(B') differs from U(T) and avoids a, as a would have to fit wholly into B'.

If X has an arm of size above n, at most one of the extensions of T can accommodate it. If not, any blocked extension again forces X to replace T by a distinct arm a of size n. Two extensions avoiding a therefore suffice. The count of arms containing a justifies this conclusion even if unchanged arms are repeated. Distinct enlargements of the same arm remain distinct in the multiset after the unchanged arms are restored.

## Cheaper ready shapes

Any eligible shape of cost below t can be extended freely to cost t−1 by enlarging a nonsingleton arm. Of two distinct one-step extensions to cost t, at most one equals X. Hence every cheaper shape reaches a cost-t shape different from X, and then two distinct live cost-s shapes. All intervening shapes are live by downward closure.

If a selected shape in the suffix of cost less than s were ready there, both of these cost-s extensions would be selected by initial affordability. Both would be ready by transitivity. This contradicts the uniqueness just proved. Therefore Y, the first shape in the suffix, is the sole ready shape in that suffix and costs s. The original first move X is also ready at s. No suffix shape can have a new superobject of cost above s from reinstating X, since X costs t. This proves p(t+1)=2.

## Reconstructing from D

Every shape of cost s+1 is selected exactly when it avoids both X and Y. Indeed it is then live and immediately affordable after those two moves. Thus D is determined by the pair.

Every cost-s shape containing X or equal to Y is outside the shadow of D. Every other cost-s shape Z is live after X, selected by affordability, and fails readiness at s. It has a selected strict superobject of cost greater than s. Interpolate from Z to that superobject at cost s+1. Delete leaves or unary vertices outside the retained image in each arm. If no such deletion were possible a deepest omitted vertex would branch with all its children retained, contradicting closure under meets. The interpolant is eligible and avoids both X and Y because the selected superobject occurs after them. It therefore belongs to D. This proves the shadow formula.

Finally every cost-t shape different from X has two distinct cost-s extensions avoiding X. At most one equals Y. Hence at least one belongs to the shadow of D. The first move X alone has no two-step extension in D. Removing E(X) from the shadow complement recovers Y.

## Minimum allowances

The following additional exchange was suggested in independent review. At t=b, let P,F be the size-three path and fork. Ignore the fixed singleton of Pair. A minimum shape is a multiset of two or three P,F arms. A cost-(b+1) extension replaces one arm by a four-vertex path, star, or one of the two remaining rooted trees. The path only contains P at size three, the star only F, and the remaining two each contain both.

Every Z≠X of minimum size has at least one live extension, by extending a P to the path or an F to the star. These extensions have only Z as minimum predecessor. Hence no minimum shape can be the second move, since it has an affordable live extension that must be selected. Thus the second move Y has cost b+1. As above it is the only ready shape of that cost in the suffix. Mixed Z have at least two such live extensions by their two arm types.

For constant Z there are three extensions in all. A single live extension occurs exactly when X replaces one of its arms by the other type. For example, take Z=FFF, X=PFF. Only the star extension of Z survives. In this exceptional case X is mixed, with six cost-(b+1) extensions in all. Let W be the set E(X) minus E(Z). It has at least three elements.

Suppose the sole surviving extension of Z were the actual second move Y. Replace X,Y by Z followed by all of W, in any order. In the retained suffix replace the later occurrence of Z by X. That occurrence exists by initial affordability. No other suffix term contains Z. Otherwise, if it cost more than b, interpolating above Z would yield its unique surviving immediate extension Y, which the old suffix avoids. Other minimum shapes are incomparable with Z. No member of W enters an original suffix term, since each contains X, and none enters the replacement X by size. The replacement X has no earlier minimum predecessor equal to itself and the old later terms already avoided X. All allowances fit, and the new play is longer. This contradicts optimality.

Consequently for every minimum Z distinct from X there is a live cost-(b+1) extension different from Y. It is selected and cannot be ready. This excludes every cheaper ready shape in the suffix and gives exactly what the shadow reconstruction needs. Thus all four claims also hold at t=b.

## Why a legal prefix alone is insufficient

For a merely legal Pair opening at $t=8$, suppress the fixed singleton. Let $X=(F_3,P_4)$, $Y=(P_3,P_5)$ with fork $F_3$ and paths $P_j$. The only extension of $Z=(P_4,P_4)$ avoiding $X$ is $(P_4,P_5)$, which contains $Y$. Thus $Z$ falls outside the shadow despite lying outside $E(X)\cup\{Y\}$. This example concerns the shadow identity, leaving the cost-$t$ extension lemma intact.

## Finite checks

[The enumeration](tools/two_moves.py) constructs the adjacent cost layers by pruning leaves and splicing unary vertices. For each possible first move it checks that all live next moves have nonempty, pairwise distinct sets of live extensions. It also counts candidate pairs with fewer than two surviving extensions. It never computes an optimum. These checks cover only the listed allowances.

```text
game t count_t count_t+1 count_t+2 pairs min_available deficient
Pair 7 3 8 28 12 1 2
Pair 8 8 28 76 168 4 0
Pair 9 28 76 221 1922 2 0
Pair 10 76 221 602 16116 4 0
Pair 11 221 602 1674 130890 2 0
Pair 12 602 1674 4577 1001134 4 0
Three 9 4 12 47 30 1 2
Three 10 12 47 152 468 4 0
Three 11 47 152 484 6716 4 0
Three 12 152 484 1469 71952 2 0
Three 13 484 1469 4427 705260 4 0
Three 14 1469 4427 13053 6483949 4 0
```

[Related work, scope and potential reviewers](PRIOR_ART.md#recovery-from-cost-t2) · [Research index](RESEARCH.md)
