# Which parts of a longest play are forced?

**Status.** Lean now verifies [the phase boundaries and the terminal path sequence](Phases.md). The [two-coordinate classification](TwoCoordinates.md) is also verified, including the count of endings. The word rule in three or more dimensions and size rigidity throughout the comb phase still need proof. [Small tuple experiments](tools/tuple_words.py) independently enumerate all optimal continuations and compare the exact lists with the proposed word rule. They agree in 13 small cases, including all 12 optima for three coordinates starting at budget 1. An attempted larger run at two coordinates and budget 4 was stopped for excessive memory use. No TREE(3) play has been enumerated at the full horizon.

The proposed conclusion is that **every longest play has the same sequence of tree sizes throughout the comb phase**. The tree shapes can differ. For the verified last two layers, if $N=\mathrm{TREE}(3)=2^z-1$, fixing the final colour leaves exactly $(N+1)/8$ possible suffixes starting at turn $z$, up to isomorphism of each tree. The last $3\cdot2^{z-2}-1$ terms have just two possible forms.

## 1. Every optimum respects the affordable boundaries

Suppose a game splits into outsiders and insiders. An outsider cannot embed in an insider. Assume the first insider can be extended by one vertex within the insider class, and in every optimum all later outsiders were affordable on that first inside turn. This last hypothesis is the [Affordable condition](src/GlobalExchange.lean).

Move the later outsiders, in order, just before the first insider. The play remains legal. If there was even one such outsider, the first insider now has room for an extension. Insert the extension immediately before that insider. It cannot enter any following tree by size or transitivity, and no preceding outsider enters it. This improves the optimum, a contradiction. The first insider must also have spent its original budget in full by the same insertion. Both blocks must maximize their own lengths, since replacing either by a longer block preserves legality and only helps subsequent budgets.

Apply this after [Blocks.all](TreeThree/Blocks.lean) fixes the one-colour start. A unary root preserves all the relevant one-colour classes. The following cuts use affordable bounds already available in Lean.

* [BinarySplit.affordable](TreeThree/BinarySplit.lean) forces all nonbinary trees before all binary trees. [GlobalComb.affordable](src/GlobalComb.lean) forces all noncombs before all combs. These classes are nested in the needed order, so each optimum has consecutive blocks of nonbinary trees, binary noncombs and combs.
* Inside the comb block [VerifiedCombExchange.affordable](src/CombExchange.lean) cuts at two or fewer forks. [VerifiedFinalExchange.affordable](src/FinalExchange.lean) cuts that suffix at one or fewer forks. Apply [Optimum.postpone](TreeThree/Optimum.lean) to the successively shorter optimal prefixes with at least $r$ forks, for $3\le r<f=\lfloor(u-1)/2\rfloor$ and comb start $u$. The top block uses just $f$ forks by the [initial size argument](TopLayers.md). All required classes occur since their minimum trees would otherwise be appendable at the corresponding cut.
* After a path of $a$ vertices any later one-fork comb has at most $a$ vertices, since deleting one side leaf gives a path. This supplies the last affordability condition directly.

Thus every optimum plays successive exact fork counts $f,f-1,\ldots,0$. The already proved phase lengths fix their clocks. An exact $r$-fork comb is a tuple of $m=r+1$ unary run lengths, ordered coordinatewise, with constant overhead $2r+1$.

## 2. Proposed classification of every optimal tuple play

In $\mathbb N^m$ let the initial sum budget be $d\ge0$ and increase by one per move. Write $B_m(d)$ for the next budget at optimum. The [tuple theorem](TreeThree/Tuples.lean) gives $B_m(d)=A(m+1,d-1)$ for $d>0$ in the [Ackermann convention](FourFork.md), and $B_m(0)=1$.

For $m=1$ descend from $d$ to zero. For $m\ge2$ the proposed complete rule is as follows.

1. Choose a word of length $d$ over the $m$ coordinates. First play its count vector $p$.
2. For each letter $i$ in order, decrease $p_i$ by one. Play an arbitrary optimal $(m-1)$-tuple history, inserting a zero at $i$ and adding the updated $p$ to every term.
3. Use initial budgets $b_1=2$ and $b_{j+1}=B_{m-1}(b_j)+1$ for these successive smaller histories.

This always works. At each block the earlier terms dominate the previous $p$, and the new terms fall below it at $i$. The budget recurrence subtracts the updated coordinate sum. The block lengths agree with the lexicographic construction, which uses the same letter throughout.

**Why these are the only possibilities.** Pad each tuple by its unused budget as a last coordinate. At degree $t$ let $F_t$ be the degree-$t$ multiples of the padded moves seen through that turn. The next set is the upper shadow of $F_t$ plus one fresh monomial. In the comparison play choose the lexicographically greatest available monomial, with slack last. Its forbidden set stays an initial lex segment, since taking the shadow preserves initial segments. Equivalently this plays the constant-letter rule above recursively, exhausting each fixed first-coordinate slice before reducing that coordinate.

By [Macaulay's shadow inequality](TreeThree/Macaulay.lean), every play has at least the comparator's forbidden count each turn. The minimum shadow size is strictly increasing in this count. Adding the next lex monomial $v$ adds at least $v$ times the last variable, since any different parent of that product is lexicographically smaller. Any excess therefore persists. On the comparator's final turn the forbidden set fills the degree, so an equal-length play must have identical counts at every turn and minimum shadow growth at every nonfinal turn.

At the first turn and each block end the comparator forbids exactly all multiples of one monomial of degree $k$, where $k$ runs from $d$ down to zero. Indeed after a block all monomials with first exponent at least $k$ are covered. Thus the count on such a turn $t$ is $\binom{t-k+m}{m}$. A minimum-growth monomial set of this size must also consist of all multiples of a single degree-$k$ monomial. Divide out its greatest common divisor, which preserves size and shadow size. The resulting set has degree $t-k$ by [Murai, *Gotzmann monomial ideals*, Lemma 1.5 and the observation following it](https://arxiv.org/pdf/math/0504528#page=4). Hence it fills that whole degree. The singleton first turn and the completely filled final turn follow directly.

The first tuple must use its full budget by insertion, so every common factor has slack exponent zero. The new common factor divides the old one because the forbidden set includes all later-degree multiples of the old factor. Its degree drops by one. Consequently exactly one real coordinate $i$ decreases. Every tuple in that block is divisible after padding by the new factor and avoids the old one. Subtracting the new vector leaves coordinate $i$ zero. The other coordinates form a legal smaller game with precisely the optimal length, by the fixed comparator clocks. The reset indices and factors recover the word uniquely.

Thus the number $C_m(d)$ of optimal histories would satisfy

$$
C_1(d)=1,\qquad C_m(d)=m^d\prod_{j=1}^d C_{m-1}(b_j).
$$

Induction also fixes the sequence of coordinate sums, hence the size of every comb at every turn. In particular at the start $z$ of the one-fork block the tuple budget is $d=z-3$. [TerminalAssembly.nextOne](src/TerminalAssembly.lean) gives $N+1=2^z$. There are $2^{z-3}$ words and the path phase is forced. Its $2^{z-1}$ paths descend in vertex count to one. Immediately before them the last one-fork block consists of $2^{z-2}-1$ tuples descending along one axis, since $B_1(b)=2b+1$ gives $b_j=2^{j+1}-2$. Every word is attainable after the same earlier optimum by the phase separation.

## 3. An independent-label extension to check

For independent tuple labels with a common initial sum budget $d\ge1$, a further proposed rule is to finish each label separately, in nondecreasing dimension. At degree $t$ the free counts per label are bounded by the capacities $\binom{t+m}{m}$ for their respective dimensions. Macaulay bounds the next free counts by the degree-$t$ Macaulay growth of each count. Concentrate free counts into the largest capacities first. This weakly improves the bound by applying [León Sánchez and Ovchinnikov, corrigendum, Lemma 1.2](https://arxiv.org/pdf/1710.07632#page=3) to pairs, filling the larger capacity or emptying the smaller. The lex play attains this concentration by exhausting the smallest dimension first. For equal dimensions see also their [original Proposition 3.13](https://arxiv.org/pdf/1508.07508#page=12) with the cited correction.

A first switch away from an unfinished smallest label should lose strictly. Before the switch its forbidden count plus one still fits its own rank. Minimum shadow size at a fixed number of variables is independent of degree once the count fits, since multiplication by the first variable preserves initial lex segments. It is strictly subadditive for at least two variables. Translate two extremizers into a common larger degree so that the largest first exponent of the first set is one below the smallest of the second, with a chosen pair of such points differing by one unit transferred between the first two variables. This is possible by adding sufficiently large common offsets. The sets are disjoint and their shadows intersect. Opening a larger-dimensional label costs at least the same shadow as opening an equal one. Formal verification of this extension remains open.

### Equal dimensions and independent labels

**Paper deduction from existing results.** Suppose all $n$ labels have the same dimension $m$, and comparisons require equal labels. With the strictly increasing budgets $d,d+1,\ldots$, the optimal next budget is $B_m^{[n]}(d)$. There is an optimum exhausting one label at a time. This is an existence statement. Necessity of the order of the blocks and the mixed-dimension case require separate arguments.

To obtain the upper bound, append the slack coordinate to each tuple, retaining its label. A comparison of the padded vectors in chronological order would compare their unpadded vectors. The reverse comparison is impossible because total degrees strictly increase. Thus the padded list is an antichain in dimension $m+1$ with $n$ independent labels. The maximum in that game is attained by concatenating $n$ greedy antichains, one for each label, with each starting at the budget left by its predecessor. [León Sánchez and Ovchinnikov, Proposition 3.13](https://arxiv.org/pdf/1508.07508#page=12).

To check that the bound transfers back, use the slack coordinate last in [their greedy rule (3.8)](https://arxiv.org/pdf/1508.07508#page=8). At a prescribed total degree the rule chooses the greatest available vector in lexicographic order. Suppose the projection of some earlier vector lies below a later projection $y$ of the same label. Choose the **earliest** such vector and call its projection $x$. Its slack must be positive, or the full earlier vector would lie below the later one. Equality $x=y$ would also compare the full vectors. Thus $x_i<y_i$ for some real coordinate $i$. Move one unit from slack to $i$ in the earlier vector. Its projection is still at most $y$, so no predecessor of the same label could forbid it by the choice of the earliest index. It is lexicographically greater at the very same degree, contradicting the greedy rule.

Consequently each greedy block projects to a valid bad sequence. Each is optimal on its own label by the same padding and projection argument with $n=1$. This proves the formula on paper. An arbitrary padded antichain need not project to a bad sequence. For example $(0,1),(2,0)$ is an antichain at consecutive budgets, but deleting the last coordinate gives $0,2$. This is why the greedy choice matters. The argument has not been formalized in this repository.

## Limit

If confirmed, these deductions would classify comb layers whose lengths are already known and suggest sharper bounds for independent tuple copies. They do not compute the colour endpoint $W$, the nonbinary endpoint $v$ or the binary-noncomb endpoint $u$. Effective application there needs control of comparisons **between** different labels, and an analogue of the strict shadow comparison on reachable tree families. [ProfileResearch](ProfileResearch.md) records a failure of ordinary nested shadow minimizers for nonbinary trees.
