# Three admits no Macaulay order across these three ranks

**Paper argument for review.** Fix $t=3m+2\ge14$ and $n=m+1$, so $n\ge5$ and $t+1=3n$. This includes $t=844424930131967$, $m=281474976710655$, and $n=281474976710656$. No optimality assumption on a play is needed.

A rank-$r$ element is an unordered multiset of three unlabelled rooted trees of total size $r$, each with at least three vertices. Comparison uses a matching of arms by injective meet-preserving embeddings with moving roots. Write $E(D)$ for the set of distinct elements at the next rank above some member of $D$. Use $E(X)$ for a singleton. This is the upper shadow in the order graded by total size. Interpolation follows from [Second.between](TreeThree/SecondBetween.lean).

Suppose the ranks $t,t+1,t+2$ can be linearly ordered within each rank so that every initial segment minimizes the size of its upper shadow among subsets of the same size, and the shadow of every initial segment is itself initial. These are the two Macaulay requirements in the upward convention. See [Beall et al., §2](https://arxiv.org/abs/2502.15166). We obtain a contradiction using only singleton and six-element segments.

## The first singleton

For a single tree $T$ let $u(T)$ and $v(T)$ count distinct one- and two-vertex extensions. The elementary counts in [the local shadow calculation](Shadow.md) give $u(T)\ge3$ and $v(T)\ge8$ for every arm. A star $S_k$ on $k\ge3$ vertices has $u(S_k)=3$. For a multiset the one-step count is the sum of $u$ over its distinct types. The multiset difference recovers the old arm removed and the new arm inserted. Since $3\nmid t$, every first shape has at least two types. Two stars of size $m+1$ and a star of size $m$ attain six extensions. Thus any first singleton $X$ in a Macaulay order has six extensions, and $X=A,A,B$ with $|A|\ne|B|$ and $u(A)=u(B)=3$.

In fact $|E(E(X))|\ge30$ by the local shadow calculation. The following direct count of **at least 28** suffices. The groups below are disjoint by the multiplicities of the two old types.

* Extend one $A$ by two vertices. At least eight outcomes retain one $A$ and at least one $B$.
* Extend $B$ by two. At least eight outcomes have at least two copies of $A$.
* Extend both copies of $A$ once each. There are six unordered pairs with repetition from the three possible extensions. None of the results contains $A$.
* Extend one $A$ and the $B$ once each. Forbid the smaller arm from becoming the larger old type. This leaves at least two choices on the smaller arm and three on the larger, giving at least six outcomes because their new sizes differ. These have exactly one $A$ and no $B$.

Hence an initial segment of size six at rank $t+1$ would have to lose at least 28 elements at the next rank.

## A smaller unrestricted shadow

Let $U$ add a unary parent and let $R_j(k)$ be a root with $j$ children of type $P_2$ and $k-1-2j$ leaf children, where $P_i$ denotes an $i$-vertex path. The following six distinct trees all have size $n$.

| Tree | Upper bound on $u$ |
| --- | ---: |
| $S_n$ | 3 |
| $U(S_{n-1})$ | 4 |
| $U^2(S_{n-2})$ | 5 |
| $R_1(n)$ | 5 |
| $R_2(n)$ | 5 |
| $P_5$ if $n=5$, $U(R_{(n-2)/2}(n-1))$ if $n$ is even, $R_{(n-1)/2}(n)$ if $n\ge7$ is odd | 5 |

Indeed $u(U(T))=1+u(T)$ for a nontrivial child here. A branching root has two changes to its root and the sum of $u$ over distinct child types. The singleton has one extension and $P_2$ has two. A branching root with all children of type $P_2$ therefore has four extensions, and a mixture of leaves and $P_2$ has five. At $n=5$, $P_5$ has five. The final even case has one unary parent above a nonstar branching root, distinguishing it from the two earlier unary choices.

Take the six rank-$(t+1)$ shapes $T,T,T$ from this table. Their combined shadow has at most $3+4+5+5+5+5=27$ elements. In fact different triples of this form have disjoint shadows because the two unchanged arms identify the triple. This contradicts minimality of the initial six-element segment.

For a shorter uniform list one may replace the last row with $U^3(S_{n-3})$, whose one-step count is at most six. The resulting upper bound of 28 still contradicts the stronger lower bound 30 in the local calculation.

## Scope

Thus the unrestricted six-set shadow problem and the shadow problem for six omissions attainable after one move differ already in the actual Three game. At least three more shapes are omitted in the latter by the count 30 versus at most 27. This rules out a rank-wise Macaulay compression on the three displayed ranks. The proof neither uses nor establishes the proposed cap-$(t+3)$ optimum. It leaves open compression tailored to reachable omissions.

For comparison, the earlier [nonbinary example](ProfileResearch.md#5-no-nested-shadow-minimizers-even-in-the-nonbinary-game) concerns a different tree class and nested minimizers within a rank. The witness here uses compatibility of the orders in consecutive ranks. We have not proved that minimizers within one rank of Three alone cannot be nested.
