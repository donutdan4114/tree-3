# A verified arithmetic upper bound for TREE(3)

Let $\mathbf 0$ denote the empty type, $\mathbf 1$ a singleton and $\oplus$ a tagged sum. Write $T(A,L)$ for the tree expression defined below. Put

$$
P_3=T\big(\mathbf 1\oplus(\mathbf 1\oplus\mathbf 1),[\,]\big).
$$

The upper bound is

$$
\boxed{\mathrm{TREE}(3)+1\ \le\ B(P_3,1).}
$$

The right side is a recursion on finite expressions and natural numbers. It uses finite lists, integer arithmetic and maxima. Evaluating it requires no tests for embeddings or searches through legal tree histories. Its value is computationally out of reach. The theorem gives an upper bound only.

[Horizon.native](TreeThree/Horizon.lean) is the Lean statement for StandardTree.TREE. The argument below describes the definitions of [UpperOrder](TreeThree/UpperOrder.lean), [UpperBound](TreeThree/UpperBound.lean) and [UpperRaw](TreeThree/UpperRaw.lean) and the proof connecting them to the game. The definitions here are the arithmetic variant used by Lean. The earlier [paper proposal](UpperResearch.md) assigns budgets differently and starts after the first two turns. Its numerical expression may differ.

## 1. Expressions and their values

A play starting at turn $n$ consists of values $x_0,\ldots,x_{k-1}$ of a common expression $P$. The cost of $x_i$ is at most $n+i$. For $i<j$ we require $x_i\not\preceq x_j$. We call such a sequence bad. Its endpoint is the next unused turn $n+k$.

In Lean, Code is the expression syntax, Raw is the value syntax, Valid specifies which values belong to an expression, and Emb is the comparison $\preceq$. A matching between two lists is an injection of positions taking each source item to a comparable target item. The injection can reorder positions. Equal entries at two positions still count as two occurrences.

| Expression | Values and comparison | Cost |
|---|---|---|
| $\mathbf 0$ | No values | — |
| $\mathbf 1$ | One value, comparable to itself | $0$ |
| $A\oplus C$ | Left and right alternatives, compared within the same alternative | Cost of the chosen value |
| $A\times C$ | Pairs, compared in both coordinates | Sum of the two costs |
| $M(A)$ | Finite lists compared by matching, including the empty list | $\sum_i\max(1,\mathrm{cost}(x_i))$ |
| $T(A,L)$ | Trees with the tags and labels below | One per vertex plus all label costs |

The tag $*$, represented by none, allows any number of children and takes labels in $A$. A finite tag $i$, represented by some $i$, requires exactly $i$ children and takes labels in $L_i$. We number finite slots starting at zero, in increasing order. A missing slot has label type $\mathbf 0$. The expression retains its actual list length, including trailing empty slots.

A tree enters a target if it enters any one of the target's child subtrees, or if the roots have the same tag, their labels compare and their lists of child subtrees admit a matching. This permits the root to move. An unrestricted vertex with no children and a vertex of tag zero remain distinct.

## 2. The numerical recursion

Write $R(P,n)$ for a finite list of expressions called residuals. The rules below specify its members. Repetitions and order in the enumerating list do not change any maximum. All expression constructors are literal. In particular, the algorithm retains a sum with an empty summand.

Define

$$
B(P,n)=\max\big(\{n\}\cup\{B(Q,n+1)\mid Q\in R(P,n)\}\big).
$$

The two inequalities used later are [B_base and B_step](TreeThree/UpperBound.lean). They give $n\le B(P,n)$ and $B(Q,n+1)\le B(P,n)$ for each listed $Q$.

### Constants, sums and products

$$
\begin{aligned}
R(\mathbf 0,n)&=[\,],\qquad R(\mathbf 1,n)=[\mathbf 0],\\
R(A\oplus C,n)&=[A'\oplus C\mid A'\in R(A,n)]\\
 &\quad\mathbin{+\!\!+}[A\oplus C'\mid C'\in R(C,n)],\\
R(A\times C,n)&=[(A'\times C)\oplus(A\times C')\mid
                   A'\in R(A,n),\ C'\in R(C,n)] .
\end{aligned}
$$

Here $+\!\!+$ denotes list concatenation. Both coordinates of a product receive the full budget $n$.

### Multisets

Let $\operatorname{picks}(X,n)$ list all lists of length at most $n$ with entries from $X$, allowing repetitions. For a list $V$ define

$$
\begin{aligned}
F_A([\,])&=\mathbf 0,\\
F_A(v::V)&=M(v)\oplus(A\times F_A(V)),\\
R(M(A),n)&=[F_A(V)\mid V\in\operatorname{picks}(R(A,n),n)].
\end{aligned}
$$

The function $F_A$ is bagCover in Lean. An empty list contributes the residual $\mathbf 0$.

### Trees

Let $P=T(A,L)$. Set $R(P,0)=[\,]$. To compute $R(P,n+1)$, take every $V\in\operatorname{picks}(R(P,n),n)$. Write $r$ for its length. The operation $\operatorname{fill}(H,L,V)$ produces a list of length $\max(\mathrm{length}(L),r)$ with entries

$$
\operatorname{fill}(H,L,V)_i =
\begin{cases}
L_i\oplus(H\times M(V_i)) & i<r, \\
L_i & i\ge r .
\end{cases}
$$

As above, $L_i=\mathbf 0$ beyond the supplied list. For each $V$ add the following outputs.

1. For every $C\in R(A,n)$ include $T(C,\operatorname{fill}(A,L,V))$.
2. If slot $r$ exists, write $L=L_{<r}\mathbin{+\!\!+}(H::L_{>r})$. For every $C\in R(H,n)$ include

$$
T\big(A,\operatorname{fill}(H,L_{<r},V)\mathbin{+\!\!+}(C::L_{>r})\big).
$$

These are all the outputs. The first rule treats an unrestricted root. The second treats a root of tag $r$. Both give the label and every child the same budget $n$, since the root costs one. Both use a multiset for the children stored in a new label. These choices simplify the proof and can enlarge the bound.

## 3. Termination

The recursion for $R$ decreases the pair consisting of the budget and syntax size, compared lexicographically. At the same budget it calls itself only on proper components. The recursive calls on the original tree expression decrease the budget.

For $B$ the budget increases, so we use the strict relation $Q\prec P$ proved well-founded in [Upper.wf](TreeThree/UpperOrder.lean). Constructor ranks, in increasing order, are

$$
\mathbf 0,\quad\mathbf 1,\quad\oplus,\quad\times,\quad M,\quad T.
$$

The arguments of a binary constructor are left then right. The arguments of $T(A,L)$ are $A$ followed by the **reverse** of $L$. The relation is generated by the following rules.

1. An immediate argument of $P$ is smaller than $P$, as is anything smaller than that argument.
2. If every argument of $Q$ is smaller than $P$ and the rank of $Q$ is lower, then $Q\prec P$.
3. If every argument of $Q$ is smaller than $P$ and the ranks agree, the argument lists may justify a decrease. After an identical prefix, one argument must decrease strictly. If the prefix is nonempty, the remaining tails must have equal lengths. When the very first argument decreases, the tails can have different lengths.

For the well-foundedness proof, call an expression accessible when all its predecessors are accessible, using the inductive accessibility predicate. A fixed-length vector of accessible entries supports lexicographic induction by induction on the length and accessibility of the first entry. The full argument list also supports induction, since its first entry can decrease with a new tail length, and while that entry stays fixed only the fixed-length tail needs comparison.

Prove that every expression with accessible arguments is accessible by induction on the rank and then the argument list. At the current expression $P$, prove accessibility of each predecessor $Q$ by inner induction on the syntax size of $Q$. Rule 1 follows from accessibility of an argument of $P$. In rules 2 and 3, each argument of $Q$ is itself a predecessor of $P$ of smaller syntax size, so the inner induction gives its accessibility. The outer induction now applies to $Q$. Finally, induction on syntax size gives accessibility of all expressions.

[R_lt](TreeThree/UpperBound.lean) proves $Q\prec P$ whenever $Q\in R(P,n)$. A sum decreases one argument. In a product, each new product decreases one argument, and the outer sum has lower rank. For a multiset, each $M(V_i)$ decreases its argument. The products and sums surrounding these pieces have lower ranks. For a tree, each $V_i$ is smaller by induction. All the new slot expressions are smaller by the rules for components and lower constructors. The unrestricted case decreases the first argument. The finite case changes slot $r$ to a smaller expression and only alters slots below $r$ otherwise. The finite list keeps its length. This is exactly the comparison required by rule 3. Thus the numerical recursion terminates for every input.

## 4. Why one residual covers the whole suffix

The key theorem is [descent](TreeThree/UpperDescent.lean). If $p$ is valid for $P$ and costs at most $n$, there is **one** $Q\in R(P,n)$ and a relation $e$ with the following properties.

* Every valid $x$ in $P$ avoiding $p$ has some valid representative $u$ in $Q$ with $e(x,u)$ and $\mathrm{cost}(u)\le\mathrm{cost}(x)$.
* Whenever $e(x,u)$, $e(y,v)$ and $u\preceq v$, one has $x\preceq y$.

Here avoiding $p$ means $p\not\preceq x$. The proof works for every choice of related representatives. We prove these properties by induction on the validity of $p$.

**Constants, sums and products.** A forbidden unit leaves no survivor. In a sum, change the forbidden summand using induction and leave the other summand unchanged. In a product the survivor fails at one or both coordinates. Choose a failed coordinate and apply its cover, recording the choice in the outer sum. Comparability then reflects through that same coordinate and the unchanged one. See [UpperParts](TreeThree/UpperParts.lean).

**Multisets.** Each forbidden occurrence costs at least one after the multiset charge, so at most $n$ occurrences need covers. Choose one residual per occurrence in order and collect them as $V$. The empty forbidden list matches everything. For a nonempty list, try to match the first forbidden item to any one target occurrence.

If no such occurrence exists, every target item avoids the first forbidden item. Encode all of them through its cover in the left summand $M(V_0)$. If a match exists, remove that occurrence and keep it in the right summand's $A$ factor. The remaining list must avoid the forbidden tail, since a tail matching could be combined with the removed match. Recurse on that tail. A comparison in the right summand gives separate matches for the removed and remaining occurrences. Combining them reflects the comparison even if the chosen occurrences had different positions. Moving an item out of the multiset cannot increase its cost. This argument requires no test that greedy matching succeeds whenever a full matching exists.

**Trees.** Let the forbidden tree have tag $t$, label $p_0$ and child list $p_1,\ldots,p_r$. Choose covers for the label and each child. The label gives $C$ and the children give $V$ in that order. All fit the reduced budget, and $r\le n$ when the tree costs at most $n+1$. [treeChoice](TreeThree/UpperSlots.lean) selects the corresponding output from the tree rules.

Every child subtree of a survivor also avoids the forbidden tree because the root can move. Recursively process survivors as follows.

* If the root tag differs from $t$, retain its tag and label, using the old, left summand whenever the slot has been enlarged. Process every child recursively.
* If the root tag agrees but the label avoids $p_0$, keep the tag, encode the label in $C$ and process every child recursively.
* Otherwise the root labels permit a comparison. A full matching of the forbidden children is impossible. Try to match them in order, always removing one matched target occurrence. After $i<r$ successful matches the next requirement fails. Retain the $i$ matched target children as actual children, processed recursively. Every unchosen child avoids $p_{i+1}$. Use its cover to store the entire unchosen forest in $M(V_i)$. Set the new tag to $i$ and use the right summand at slot $i$, storing the original label alongside the encoded forest.

The third case cannot occur when $r=0$. Each hidden subtree originally costs at least one. Its representative therefore fits even with the minimum multiset charge. Together with the recursive cost bounds on the retained children this proves the full cost bound.

For reflection, a comparison descending into a retained target child gives a valid descent into the original target. If roots match, the new summands distinguish unchanged nodes from those that hid children. Two nodes that hid children must agree on the failure index. Their old labels compare, and the multiset matching reflects through the cover for that same forbidden child. A match of the retained children reflects by recursion. The retained and hidden target branches are disjoint, so their two injections combine. In the other cases the old tags also agree, and the labels either compare directly or by the label cover.

[UpperMatch](TreeThree/UpperMatch.lean) proves the matching, permutation and first-failure lemmas. [UpperLift](TreeThree/UpperLift.lean) proves the recursive tree argument, and [UpperTree](TreeThree/UpperTree.lean) supplies the label and tag transformations.

## 5. From descent to TREE(3)

Given a nonempty play at $P,n$, apply descent to its first value. Replace the remaining values using the single chosen cover. Costs do not increase. Any earlier-to-later comparison among representatives would give a forbidden comparison among the originals. This gives a play one shorter at $Q,n+1$, with exactly the same endpoint. By induction on the length, the endpoint is bounded by $B(Q,n+1)\le B(P,n)$. For an empty play use $n\le B(P,n)$. These steps are [B_upper](TreeThree/UpperBound.lean) and [remove and cap](TreeThree/UpperGame.lean).

In the three-colour game the trees are nonempty, unordered and rooted. The comparison is a colour-preserving injection preserving every binary meet, and the root may move. At turn $i$ the tree may have at most $i$ vertices. Encode every node with tag $*$, and assign the three colours respectively the labels

$$
\operatorname{left}(\bullet),\quad
\operatorname{right}(\operatorname{left}(\bullet)),\quad
\operatorname{right}(\operatorname{right}(\bullet)),
$$

where $\bullet$ is the unit value. These labels cost zero and compare only for equal colours. Each vertex contributes one, so the encoded cost equals the vertex count.

A matching of the encoded child lists gives an injection of actual branches because the branch lists enumerate distinct branches. This does not require distinct encoded subtrees. At matched roots, maps from distinct source branches go to distinct target branches, so cross-branch meets are preserved. If the encoded comparison descends into a target child, apply the same argument there. Induction on the size of the target subtree gives reflection for the entire comparison. See [Upper.encoded](TreeThree/UpperBridge.lean), [the branch decomposition](src/NativeChildren.lean) and [the matching law](src/NativeMatching.lean).

Thus a longest legal play for TREE(3) supplies a bad sequence of the same length in $P_3$ starting at turn 1. [Upper.upperOf](TreeThree/UpperGame.lean) applies the preceding endpoint bound, giving the claimed $1+\mathrm{TREE}(3)\le B(P_3,1)$.

## 6. A second bound from turn 3

Let $U=T(\mathbf 1,[])$ and $D=T(\mathbf 1,[M(U)])$. [UpperCollapse](TreeThree/UpperCollapse.lean) handles the smaller palette after the initial singleton. Turn 2 uses either another singleton or an edge $X\to Y$. In the edge case no $X$ can have any strict descendant of colour $Y$. In the singleton case take $X$ to be its colour, which cannot recur, and take any $Y$.

In the suffix, replace each topmost $X$ by a terminal of tag zero, storing its child subtrees as a multiset. They are monochrome because all strict descendants avoid $Y$. All other retained vertices have the other colour than $X$ and use tag $*$. Costs are preserved. At a terminal match one restores the matching child branches with their common colour. At other vertices the usual matching and descent argument applies. This gives a bad sequence in $D$ from turn 3.

[Horizon.reduced and Horizon.upper](TreeThree/Horizon.lean) combine both inequalities to give

$$
\boxed{\mathrm{TREE}(3)\le\min\{B(P_3,1),B(D,3)\}-1.}
$$

The minimum uses both estimates without assuming either is smaller. The upper recursion has not been calibrated against other published upper bounds.

## 7. A small example of slack

The following example is a paper calculation illustrating the recursion. Let $U=T(\mathbf 1,[\,])$. The actual endpoint in $U$ from turn 3 is 8. A first three-vertex chain leaves only stars, and a first three-vertex fork leaves only chains. Either remaining class is ordered by size, hence allows at most four moves from turn 4. Smaller opening trees allow even less. Four further moves are attainable by decreasing the size from four to one.

The recursion gives $B(U,3)\ge10$. Put

$$
\begin{aligned}
J &= T(\mathbf 0,[\,]),\\
V &= T\big(\mathbf 0,[\mathbf 0\oplus(\mathbf 1\times M(J))]\big),\\
L &= \mathbf 0\oplus(\mathbf 1\times M(V)),\\
Q &= T(\mathbf 0,[L,L]).
\end{aligned}
$$

Here $J\in R(U,1)$, $V\in R(U,2)$ and $Q\in R(U,3)$ by choosing $V$ twice. A $V$ leaf costs one. In $Q$ on turn 4 play a tag-zero vertex with three such leaves stored in its label. Next play chains of lengths $5,4,3,2,1$, using tag one along each chain, tag zero at its end and empty multisets throughout. The first move cannot enter any chain because its stored multiset cannot match an empty one. The remaining moves strictly decrease in size. These six moves from turn 4 reach endpoint 10. The two children used to construct $Q$ were each given the full remaining budget. This example explains why the proof of the upper bound alone cannot determine the exact TREE(3) value.

