# A lower bound for TREE(3) from counters along a path

[Read the illustrated argument](paper/spines.pdf) · [Inspect the quantitative comparison](TreeThree/SpineGap.lean) · [See the verification transcript](verification.txt)

**What changed?** The [earlier proof](Goucher.md) kept the blue markers at two possible depths. The new proof chooses the number of levels using moves already earned. Each level has its own count of blue leaves. When a count drops, the counts below it can start over. A second kind of marker lets us replace the whole path with a longer one. The first such round already passes two earlier formulas.

The mathematics, Lean extension and exposition were developed by OpenAI Codex agents. Independent human verification and assessment of priority are pending.

## Exact statement

An embedding preserves colours, distinct vertices and the lowest common ancestor of every pair. The root can move. Let $w(x)$ be the longest legal one-colour game allowing at most $x+i$ vertices on turn $i$, starting at one. Write $g^{[m]}$ for $m$ successive applications. Define

$$
D_0(x)=w(x),\qquad D_{d+1}(x)=D_d^{[x]}(x),\qquad H(x)=D_x(x).
$$

$$
 f(m)=w^{[m]}(7),\qquad N=\lfloor f(6)/6\rfloor,\qquad L=H^{[N+2]}(N),\qquad C=7+f(6)+4L.
$$

Let $S=f^{[f(f(9)+10)+3]}(8)$ as in the [previous preview](https://github.com/donutdan4114/tree-3/releases/tag/v0.1.0). The conjunction proved by `TreeThree.Spine.comparison` gives

$$
\begin{aligned}
S+20+w(S+20)&<H(N),\\
D_2(D_1(w(8)))&<H(N),\\
H(N)&\le L<C+w(C)\le\mathrm{TREE}(3).
\end{aligned}
$$

The second formula comes from [Deedlit's 2013 answer](https://math.stackexchange.com/a/320162). Its subscript 2 denotes our $D_1$ and subscript 3 denotes $D_2$. Both benchmarks are compared algebraically in the project's convention. The new proof does not rely on the validity of the original sketches. We make no claim of having surpassed every proposed bound. [Wythagoras's 2015 MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3/216362#216362) involves ordinal estimates that need separate comparisons. The number $w(x)$ is itself a maximum. The [arithmetic bound](LowerDesign.md) is a different kind of result.

## How much bigger is the guarantee?

Take $B$ to be the larger of $D_2(D_1(w(8)))$ and $S+20+w(S+20)$. In [SpineGap.lean](TreeThree/SpineGap.lean), `prior` is $B$ and `twos` is $T$, with $T(0)=1$ and $T(n+1)=2^{T(n)}$. A tower of height $n$ contains exactly $n$ twos.

- `factor` proves $B\cdot2^B<C+w(C)$. Doubling $B$ once per previously guaranteed move still falls short.
- `gap` proves $B<T(B)<T^{[B]}(B)\le H(H(N))\le L<C+w(C)\le\mathrm{TREE}(3)$. Only two diagonal steps are needed for the tower comparison.

The [manuscript](paper/spines.pdf) gives a small example on page 1 and the algebraic proof on page 3. The size comparison concerns two specific benchmarks. It gives no estimate of how close the resulting score is to the maximum.

## What keeps the moves legal?

In the [diagram on page 4](paper/spines.pdf#page=4), a green vertex carries a green tree, some blue leaves and some blue vertices with one green child. Call this a body. Build a spine by adding green parents above it, each accompanied by zero or more blue leaves. A row means one of these parents together with its blue leaves. Its counter is the number of those leaves.

- **Within one depth**, the deepest blue vertex forces a path of exactly the same length in the target. Distinct child branches at a vertex map into distinct branches. Thus every counter in the source is at most its counterpart. For example, counters $(2,0)$ cannot enter $(1,50)$ even with all those extra leaves in the second row.
- **Between depths**, more rows cannot enter fewer. A path to a deepest blue vertex would have to get shorter.
- **When replacing the entire spine**, reduce the number of blue vertices with a green child. These vertices must retain a descendant in any embedding. No number of additional blue leaves compensates for losing one.
- **At the end**, discard blue. Every earlier tree used either blue or the initial red, so a complete all-green game fits.

## Reading the formalization

All names below are in `TreeThree.Spine`. Lean uses `rounds` for $L$ and `count` for $C$. The top-level theorem says how long one can play. It does not compute the optimal length.

| Step | Lean source | What to check |
| --- | --- | --- |
| Fixed opening | [SpineJoin](TreeThree/SpineJoin.lean) | `sixLegal` checks turns 2 through 7. `avoidSix`, `avoidSixSplit` and `avoidSplit` prove separation. |
| Two branches containing blue below green | [SpineFork](TreeThree/SpineFork.lean) | `splitSlot` adds four fixed vertices, as required by the turn-8 construction. |
| Initial budget | [SpineStart](TreeThree/SpineStart.lean) | `opening` gets at least $f(6)$ moves. The estimate $w(2)\ge5$ gives the required starts at turns 14 and 19. |
| Shape constraints | [SpineShape](TreeThree/SpineShape.lean) | `depth` and `reflect` deal with skipped rows and root movement. |
| Scheduling | [SpineSchedule](TreeThree/SpineSchedule.lean) | `schedule` proves the arithmetic for any play predicates meeting its hypotheses. |
| Realization | [SpinePlay](TreeThree/SpinePlay.lean) | `realize` implements those predicates using trees. At $a$ long arms and $d$ rows the cost is $2a+2x+2d+4$ and the length is at least $2D_d(x)$. |
| Restarting | [SpineReset](TreeThree/SpineReset.lean) | `pair` uses depths $x+1,x$. Then `resets` drops one long arm at a time from $N+1$ down to zero, allowing $N+2$ pairs. |
| Comparisons | [SpineCompare](TreeThree/SpineCompare.lean) | `surplus` and `deedlit` hold at every level at least 3 and every input at least $w(8)$. |
| Assembly | [SpineBound](TreeThree/SpineBound.lean) | `seed` proves $N\ge w(8)$. `colour` joins the plays. `lower` adds the one-colour tail. `comparison` states the comparisons after one diagonal step. |
| Size of the gain | [SpineGap](TreeThree/SpineGap.lean) | `weakExp` bounds $w$ below by exponentiation for inputs at least 3. `gap` and `factor` compare the new score with iterated towers and repeated doubling. |

The written proof counts long blue arms directly. Lean instead shows that a long arm and a green payload cannot both fit through the unique continuation of a row. The written proof of $w(r)\ge2^r$ for $r\ge3$ uses stars with stems followed by descending paths. Lean obtains the exponential estimate from verified comb bounds.

## Reproduction and limitations

Use [the pinned build instructions](README.md#reproduce-the-verification) and run `./verify.sh`. The newly added Python check uses the direct unordered embedding test in [check_opening.py](check_opening.py). It enumerates 312 spines with up to two rows and nonempty bottom markers, tests all ordered pairs, and checks 24 opening forks against all 312 spines. A hit is a pair admitting at least one embedding. These finite checks supplement the general proof.

Independent reviewers can help most by checking that the definitions capture the intended game, checking the estimates in the PDF against the corresponding Lean statements, or identifying a prior construction that subsumes the variable-depth iteration. If you report a comparison, give the source, the embedding convention and the indexing of the one-colour game. See [Continuing the work](README.md#continuing-the-work) for the handoff policy.
