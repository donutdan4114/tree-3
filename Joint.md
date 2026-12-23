# Bounding the remaining parameter from both sides

The [Lean interval theorem](TreeThree/Bracket.lean) gives bounds on the starting turn $u$ of the final comb game. This is the parameter whose evaluation would determine TREE(3). The result narrows the search to values consistent with the upper and lower estimates. No equality of endpoints has been proved.

## Share the size budget

In the [original recursion](UpperVerified.md), several parts of the same forbidden move could each use the entire budget. For example, a pair of trees with just two vertices to spend must be a pair of singletons. The old arithmetic recursion could act as if each member used two vertices. [Joint.pairExample](TreeThree/JointBound.lean) proves that starting at turn 2, the new first unused turn is exactly 3 on this example. The old estimate is at least 4.

Keep the original expression language and replace the list of residual expressions by [Joint.cuts](TreeThree/JointCuts.lean).

* For a product at budget $n$, split $n$ as $i+(n-i)$ and give each component only its share.
* For a multiset, give each occurrence a positive share. All the shares together must cost at most $n$.
* For a tree at budget $n+1$, reserve one vertex for the root. Divide the remaining $n$ between the root label and the children, charging at least one vertex per child. A fixed-arity tag must agree with the child count.

Every actual move funds one such allocation. [Joint.descent](TreeThree/JointDescent.lean) uses its actual component sizes to prove that one resulting expression can represent the entire set of survivors. The representation reflects comparisons and does not increase size. The earlier well-founded order still works because [Joint.subset](TreeThree/JointCuts.lean) shows that every new alternative was available before.

Let $J(P,n)$ be the maximum of $n$ and the numbers $J(Q,n+1)$ over the new alternatives $Q$. Use $P_3$ for the original three-colour code and $D$ for the collapsed two-colour code starting on turn 3. See [UpperRaw](TreeThree/UpperRaw.lean) for the first code and [UpperBound](TreeThree/UpperBound.lean) for the second. Put

$$
b=\min\{J(P_3,1),J(D,3)\}-1.
$$

[Joint.comparison](TreeThree/JointHorizon.lean) proves $\mathrm{TREE}(3)\le b$ and shows that $b$ is at most the previous ceiling. Whether the second inequality is strict here is unknown. A representation can still include survivors that cannot coexist in the original game.

## Use the exact endgame in reverse

Let $S(t)=4b_{\operatorname{endpoint}(t)-3}-1$ with $b_0=2$ and $b_{i+1}=2^{b_i}$. The function [endpoint](TreeThree/Layers.lean) is an arithmetic recurrence using Ackermann functions. [Optimum.tree](TreeThree/Optimum.lean) gives $\mathrm{TREE}(3)=S(u)$. The function is increasing for $t\ge3$. Moreover $t\le S(t)$. Thus for $n\ge7$ we can find the last $j$ with $S(j)\le n$ by bisection between 0 and $n+1$. Call it $L(n)$.

Let $P_3^{\rm low}$ be the [new lower bound](Ranks.md) and $e$ the maximum of the earlier marker floor and the [noncomb construction](TreeThree/Bootstrap.lean) financed by the new coloured prefix. The verified constraints give

$$
a=\max\{e,L(P_3^{\rm low}-1)+1\}\le u\le L(b)=c.
$$

[Bracket.admissible](TreeThree/Bracket.lean) proves this interval captures exactly the three constraints $e\le u$ and $P_3^{\rm low}\le S(u)\le b$. It does not show that every candidate can actually occur. The refined bounds are

$$
P_3^{\rm low}\le S(a)\le\mathrm{TREE}(3)\le S(c)\le b.
$$

The ceiling $S(c)$ uses only arithmetic and can also replace the horizon in the [finite product identity](Product.md). The calculations are far beyond direct evaluation. Bisection is useful here as a mathematical inverse, with no practical numerical estimate implied.

## Context from other fields

The general method of deleting a first move and bounding the remainder by a simpler ordered set appears in [Schmitz and Schnoebelen on Higman's lemma](https://www.lsv.fr/Publis/PAPERS/PDF/SS-icalp11.pdf) and in [The Complexity of Nested Reset Counter Systems, definitions 23–25 and proposition 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.11/LIPIcs.LICS.2026.11.html). The latter explicitly distinguishes the exact residual from its overestimate. Those results do not supply an equality for the tree game here. Shared sizes address one source of overestimation. A reverse construction or a proof that the extra alternatives cannot improve the maximum is still necessary.

## Use an optimal opening before taking the upper bound

[OpeningTwo.joint](TreeThree/OpeningTwo.lean) guarantees a longest game whose second and third moves are one of two pairs. Both begin with an edge whose parent is 0. Both third moves have exactly three vertices and root colour 0. This has a direct consequence for the upper recursion.

The [two-colour encoding](TreeThree/UpperCollapse.lean) packs a vertex of colour 0 together with the forest directly below it into a terminal carrying a multiset. The third move is therefore a terminal with a multiset of total cost two. Its entries are nonempty one-colour trees. Two singletons or a single two-vertex path exhaust the possibilities. [OpeningCeiling.casesTwo](TreeThree/OpeningCeiling.lean) proves that one of two resulting expressions represents every survivor of that third move, with comparisons reflected and cost bounded by the original cost.

For the formula below, $D$ still denotes the earlier two-colour *code*, distinct from the name of one opening. Let $F$ and $P$ be the expressions [fork and pathCode](TreeThree/OpeningCeiling.lean) produced by these two multisets. Both occur in the earlier list of 27 entries at turn 3, counted with repeats. The new ceiling is

$$
 b_* = \min\bigl\{J(P_3,1),\max\{J(F,4),J(P,4)\}\bigr\}-1.
$$

[OpeningCeiling.restricted, upper and monotone](TreeThree/OpeningCeiling.lean) give $\mathrm{TREE}(3)\le b_*\le b$. The proof needs one common optimal opening. It makes no assumption on which of the two wins. The theorem `discarded` exhibits an old alternative different from both retained codes. A shorter list of alternatives can have the same maximum, so strict numerical improvement is open.

Write $c_* = L(b_*)$ for the inverse used above. The [updated interval and bounds](TreeThree/OpeningCeiling.lean) give

$$
a\le u\le c_*\le c,\qquad S(a)\le\mathrm{TREE}(3)\le S(c_*)\le\min\{b_*,S(c)\}.
$$

The two branches above concern the two-colour estimate. The independent three-colour estimate is still included. The proof also supplies a smaller or equal cutoff for the finite product.
