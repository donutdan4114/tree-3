# Can shadows or linear programming certify an optimum?

These are paper arguments and reproducible finite checks. They give restrictions on potential algorithms. They do not evaluate TREE(3), improve the numerical bounds, or establish publication priority.

Use the [profile notation](ProfileResearch.md) for unordered rooted trees with colour- and meet-preserving embeddings, allowing the root to move. Rank is vertex count. At turn $k$ a tree costs at most $k$ vertices. The first budget is $t$, and an optional rank cap $R$ applies on every turn.

## 1. Ordering a fixed set

For a fixed ideal $S$ of $L$ trees, reverse the play. Every tree must now precede each of its strict supertrees. A rank-$r$ unit job with reversed completion time $C$ has to satisfy $C+r\le t+L$. Thus [Lawler's sequencing theorem, §2](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1971/Archive/ERL-m-327.pdf#page=4) applies with nondecreasing costs $C+r$. It places a smallest-rank maximal element last, recursively. The equivalent [profile test](TreeThree/Profile.lean) uses

$$
p_S(k)=|\{x\in S:\text{every supertree of }x\text{ in }S\text{ has rank at most }k\}|.
$$

The criterion is $p_S(k)\ge\min(L,k-t+1)$ for all $k\ge t$. It leaves the choice of ideal open. A maximum play is an ideal by [the insertion argument](ProfileResearch.md). For any smaller target length repeatedly remove the last occurrence of the largest rank. This preserves ideal closure because the removed tree is maximal. All later trees are strictly smaller and still fit when advanced one turn.

## 2. Averaging exact profiles has an unbounded gap

[Stanley, Corollary 1.3](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf#page=4) characterizes the vertices of the order polytope as filter indicators, hence ideal indicators on reversing the order. Consider an even stronger starting point. Take the convex hull of the pairs $(1_S,p_S)$ over **all ideals of exactly $L$ trees** through rank $R$. Impose the profile inequalities on the resulting average. This relaxation accepts exponentially growing lengths even though the uncapped optimum is finite.

**Construction.** Write $F_j$ for the full eligible ideal through rank $j$. Take a fixed subideal $C$ of the whole class. Set $L=|C\cap F_R|$, $B_j=|F_j\setminus C|$, and assume
$$
\sum_{j=t}^{\infty}1/B_j\le 1-\delta,\qquad \delta>0.
$$
Suppose $\delta L\ge R$ and $L>|F_t|$. Let $J$ be least with $|F_J|\ge L$. For each $t\le j<J$ start with $F_j$ and add members of $C\setminus F_j$ by increasing rank until reaching size $L$. This fits through rank $R$ and preserves ideal closure. Every member of $F_j\setminus C$ is ready by $j$, as none can enter any added tree.

Give this ideal probability $1/B_j$. Place the remaining mass on an increasing-rank prefix of $F_J$ of size $L$. At $t\le k<J$ each $j\le k$ contributes at least one to the mean profile. At $J\le k<R$ the residual probability alone contributes at least $\delta L\ge R$. At $k\ge R$ every profile equals $L$. Thus all tests hold in expectation. A certificate formed only by taking a nonnegative weighted sum of these tests cannot exclude $L$ either.

* For uppercase TREE(3), $t=1$, take $C$ to consist of trees in one fixed colour. Coloured chains give $B_j\ge3^j-1\ge (2/3)3^j$, yielding $\delta=1/4$.
* For [class $D$](WCompare.md) at $t=4$, take $C$ to consist of the trees rooted at 0. Each has only one zero, so every eligible predecessor is again in $C$. Add a 0-leaf to the root of any all-1 tree through size $j-1$ to obtain distinct members outside $C$. There are at least $n-1$ one-colour shapes of each size $n\ge2$, by varying the root degree. Thus $B_j\ge 1+(j-1)(j-2)/2$. Summing $2/((j-1)(j-2))$ gives one, and at $j=4$ the improved bound $1/4$ saves $1/12$. Take $\delta=1/12$.

In both cases $L$ grows at least exponentially. Starting with a two-vertex chain, encode each bit by prepending a unary root or a root with an extra leaf. The current tree always has at least two vertices, so decoding is unique. In $D$ prepend a final 0-root. This gives $2^m$ trees of size at most $2m+3$. The gap concerns this particular relaxation. It leaves open stronger constraints coupling early choices to later profiles.

## 3. One transition has a short exact description

At a tight state in [§2 of the recurrence](ProfileResearch.md), let $F$ be the current rank and $H$ the next eligible rank. A feasible next family $G$ must omit the entire upper neighbourhood $\Gamma(x)$ of some $x\in F$. A special case of [Balas's disjunctive programming approach](https://epubs.siam.org/doi/10.1137/0606047) gives the convex hull of the indicators $y$ of feasible families by projecting

$$
\lambda_x\ge0,\quad \sum_{x\in F}\lambda_x=1,\qquad
0\le y_z\le 1-\sum_{x:z\in\Gamma(x)}\lambda_x\quad(z\in H).
$$

Indeed a distribution on feasible families induces a distribution on witnesses. Conversely draw $x$ with probabilities $\lambda$. Keep each allowed $z$ independently with probability $y_z$ divided by its displayed upper bound, taking zero if the bound vanishes. This realizes the required marginals. Coupling successive transitions would require information about the joint state.

## 4. Losing the fewest immediate extensions can be suboptimal

The nested shadow approach of [Engel and Leck](https://www.math.uni-rostock.de/math/pub/preprints/preprint/1996/pre96_21.html) requires a Macaulay ordering. [ProfileResearch §5](ProfileResearch.md) rules this out on arbitrary nonbinary families. A separate question is whether one may always minimize the number of immediate extensions lost in a reachable state.

In the **one-colour game capped at 12**, fix turns 4 and 5 to `(()()())` and `(((()())))`. Parentheses surround each list of children. The two moves are a three-leaf star and a binary fork under two unary ancestors. All seven maximal affordable choices on turn 6 have size six. Eleven size-seven trees survive the prefix.

| Turn 6 | Size-seven trees lost | Longest total play including all three moves |
|---|---:|---:|
| `(((((())))))` | 3 | 43 |
| `(((())(())))` | 2 | 74 |
| `((()((()))))` | 3 | 67 |
| `((())((())))` | 5 | 47 |
| `((())(()()))` | 3 | 75 |
| `(()(((()))))` | 4 | 39 |
| `(()(()(())))` | 3 | 75 |

The unique smallest loss scores 74. Two choices score 75. This refutes the cardinality shortcut in this capped conditional problem. Inclusion-minimal neighbourhoods remain valid, and the example gives no verdict about an uncapped optimum or the [conditional exchange in BranchSplit](BranchSplit.md).

Reproduce with `python3 -B tools/profile_experiment.py` (Python 3.10+). The [script](tools/profile_experiment.py) enumerates 7,813 shapes, 164 of which survive. Its direct recurrence chooses a maximal affordable remaining tree, removes all its supertrees and increases the turn. A nonmaximal affordable move permits inserting a larger affordable tree immediately before it, lengthening the play. At the cap, descending rank plays all survivors.

## 5. A growth identity with unary splicing

[Hoffman, Propositions 2.1–2.3](https://arxiv.org/pdf/math/0201253#page=4) studies growth and pruning of terminal leaves. For the full one-colour meet order, define $U$ to add a leaf at a vertex or insert a unary parent above it, including above the root. Let $P$ delete a leaf or splice out a unary vertex, keeping trees nonempty. Count every operation location with multiplicity. For a tree $T$ with $n$ vertices, $\ell$ leaves and $u$ unary vertices,

$$
(PU-UP)T=(2n+2\ell+u)T.
$$

Indeed growth at an old vertex $x$ commutes with deletion of a distinct old vertex, even when adjacent. The unmatched terms in $PU$ delete the new vertex in $2n$ ways, delete $x$ after adding a leaf when $x$ was a leaf in $\ell$ ways, or delete $x$ after inserting its parent when $x$ was a leaf or unary in $\ell+u$ ways. All restore $T$.

Write $g(T,Y)$ and $p(Y,T)$ for the growth and pruning multiplicities. Counting growth operations together with an isomorphism to $Y$, or equivalently reverse deletions with an isomorphism to $T$, gives $g(T,Y)|\mathrm{Aut}(Y)|=p(Y,T)|\mathrm{Aut}(T)|$. Thus $P=U^*$ for orthogonal tree vectors of squared norm $|\mathrm{Aut}(T)|$. Since $2\ell+u\ge n+1$ by summing child counts, $\|Ua\|^2\ge(3n+1)\|a\|^2$ on rank $n$.

For rank-$n$ columns $X$ and retained rank-$(n+1)$ rows $H$, let $\Gamma_H(X)$ be the neighbours in $H$. Then

$$
(3n+1)\max(0,|X|-|\Gamma_H(X)|)
\le \sum_{T\in X,\ Y\notin H}g(T,Y)p(Y,T).
$$

The retained block has kernel dimension at least the displayed deficiency. Sum the squared image norms of an orthonormal kernel basis. Only omitted rows contribute, bounded above by the omitted block's squared Frobenius norm, the right side.

**The same estimate holds in $D$ with factor $2n$.** Grow and prune vertices of colour 1 only. With $\ell_1,u_1$ counting leaves and unary vertices of colour 1, $a$ counting unary zeros and $b$ counting those with a leaf child,

$$
(PU-UP)T=(2n+2\ell_1+u_1-a-b)T.
$$

First ignore the restrictions on zeros. The same cancellation works, except that deleting $x$ itself now requires colour 1. Pruning a 1 from a valid tree preserves $D$, so restricting the operators removes terms only from $PU$. The only forbidden growth adds a leaf to a unary zero. To regain validity one must delete the new leaf or the old child if it too was a leaf. This removes $a+b$ copies of $T$. The zero vertices are incomparable, so the $a$ subtrees below unary zeros supply distinct 1-leaves. Hence $\ell_1\ge a\ge b$. Adjointness follows by the same counting argument. Using all neighbours in $D$ on the left can only decrease deficiency, with the right side still counting just growth by 1-coloured vertices.

The script checks adjointness and the commutator on all 3,047 one-colour trees through rank 11 and 751 trees in $D$ through rank 7. To use these estimates for an upper bound one still needs to control the cumulative omitted weights along a play.
