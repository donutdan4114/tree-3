# TREE(3) · Bounds and exact reductions in Lean 4

[Read the six-page manuscript](paper/spines.pdf) · [Follow the proof](Spines.md) · [Browse the results](Results.md) · [Check the build transcript](verification.txt)

**Unpublished working draft.** The [public release](https://github.com/donutdan4114/tree-3/releases/tag/v0.1.0) covers the earlier two-depth proof. This working copy contains the later variable-depth construction.

**How long can you keep drawing trees before an earlier one must fit inside a later one?** For three colours, the maximum length is called TREE(3). This project gives a construction that lasts strictly longer than two earlier formulas. It also evaluates one of the remaining stages of the exact calculation.

**How much larger?** Let $B$ be the larger of Deedlit's 2013 expression and our v0.1.0 bound. Double that score once for every move it already guarantees. Even $B\cdot2^B$ is smaller than the new guarantee. A [second Lean comparison](TreeThree/SpineGap.lean) gives a stronger result using repeated power towers.

**The value of TREE(3) is still unknown here.** OpenAI Codex agents developed the mathematical arguments, Lean extension and exposition for this project. Dan Pepin is the project initiator and contact only. He has not verified the mathematics. Independent review and a full comparison with earlier work are pending. We make no claim of priority or a world record.

## The game

On turn $i$, starting at 1, draw a nonempty rooted tree with at most $i$ vertices. Colour each vertex red, green or blue. If an earlier tree embeds into the new tree, the move is illegal.

An embedding sends distinct vertices to distinct vertices, preserves colours and preserves the lowest common ancestor of every pair. Edges can stretch into paths, siblings have no prescribed order, and the root can move. These details matter when comparing bounds.

For example, the first tree has to be a singleton. If it is red, any later red vertex would already contain that singleton. From turn 2 onward, two colours remain. The difficulty is deciding which shapes to use as the size budget grows by one on each turn.

See [Friedman's formulation](https://fomarchive.ugent.be/2006-March/010279.html), the [order model](src/FriedmanOrderBridge.lean) and the [meet-table model](src/proofs/Basic.lean).

## The new lower bound

A lower bound is a guaranteed number of legal moves. It says nothing by itself about the distance to the maximum.

Write $w(x)$ for the longest **one-colour** game with a budget of $x+i$ vertices on move $i$. This is the weak tree function in [Goucher's definition](https://cp4space.hatsya.com/2012/12/19/fast-growing-2/). Write $g^{[m]}$ for applying $g$ exactly $m$ times and put $f(m)=w^{[m]}(7)$.

**An example of the new idea.** Picture a path with two levels. The top level has two blue leaves and the next has none. Later, use one blue leaf at the top and fifty at the next level. When the depth stays fixed, leaves at the lower level cannot compensate for the missing leaf at the top. So we can restart the lower level with many more leaves. The proof does this with a variable number of levels. Dropping a different kind of blue branch lets us restart the entire path.

For the precise result define

$$
D_0(x)=w(x),\qquad D_{d+1}(x)=D_d^{[x]}(x),\qquad H(x)=D_x(x).
$$

$$
N=\lfloor f(6)/6\rfloor,\qquad L=H^{[N+2]}(N),\qquad C=7+f(6)+4L.
$$

[Spine.comparison](TreeThree/SpineBound.lean) proves

$$
\boxed{D_2(D_1(w(8)))<H(N)\le L<C+w(C)\le\mathrm{TREE}(3).}
$$

The leftmost expression is from [Deedlit's 2013 answer](https://math.stackexchange.com/a/320162) in the stated convention. The very first diagonal step $H(N)$ also strictly exceeds the full bound in our [v0.1.0 preview](https://github.com/donutdan4114/tree-3/releases/tag/v0.1.0). See the [illustrated proof](paper/spines.pdf) and [Lean guide](Spines.md). We have not established an ordering with the other estimates in the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3).

## Earlier two-depth construction

$$
f(m)=w^{[m]}(7), \qquad R=f(f(9)+10), \qquad S=f^{[R+3]}(8).
$$

[Goucher's Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) gives the leftmost benchmark. Combining [Goucher.comparison](TreeThree/Goucher.lean) with [Surplus.comparison](TreeThree/Surplus.lean) gives

$$
\boxed{f^{[5]}(8) < S < S+20+w(S+20) \le \mathrm{TREE}(3).}
$$

**Why two depths help.** Attach blue marker branches and a green subtree to the same green vertex. First play trees with the blue vertices two edges below the root. Later, place them only one edge below it. An embedding cannot shorten a path to a blue vertex. That lets the second group reuse the branch counts of the first, with a much larger budget. Every tree in both groups contains blue, so a whole all-green game can still follow.

The [illustrated note](paper/markers.pdf) proves the inequality in three pages. The [proof guide](Goucher.md) includes the opening moves, turn budgets and corresponding Lean declarations. The bound uses a one-colour maximum. A [separate arithmetic lower bound](LowerDesign.md) uses only explicit recursions. We have not established an ordering between those two project bounds.

A separate [contribution to the Googology register](https://github.com/yhay81/googology/pull/42) targets **Goucher's original fivefold inequality** in that library's own model. The stronger comparisons above are checked in this working copy.

## What would finish the exact calculation?

Start on turn 2. Allow every tree containing blue. Allow a green-only tree if it contains either a vertex with at least three children or a vertex with two children that both have descendants. Call the maximum number of moves in this restricted game $P$.

1. [Front.reduction](TreeThree/Front.lean) identifies the next turn as $u=2+P$.
2. [Optimum.exactComb](TreeThree/Optimum.lean) evaluates the next stage for every $u\ge4096$. It processes the remaining combs with at least three forks in descending order of fork count. The [Ackermann recurrence](Results.md#what-can-now-be-evaluated) gives the resulting turn $h$.
3. [Barstein's tower identity](https://hexagonmath.org/pdf/2612.03285v1#page=18) gives $\mathrm{TREE}(3)=4b_{h-3}-1$, where $b_0=2$ and $b_{j+1}=2^{b_j}$.

**Evaluating $P$ is the unresolved step.** A [terminating search](TreeThree/Search.lean) and a [finite product identity](Product.md) encode this kind of optimization. Their computational cost still prevents an evaluation at the required scale.

## Guide to the evidence

| Question | Lean declarations and notes |
| --- | --- |
| Can nonbinary one-colour trees be played before binary noncombs? | [BinarySplit.exchange](TreeThree/BinarySplit.lean) for starts at least $2^{999}$ · [proof outline](Noncomb.md) |
| How many opening pairs need consideration? | [Pairs.cover](TreeThree/Pairs.lean) and [OpeningLift.witness](TreeThree/OpeningLift.lean) give a common optimum among 18 pairs |
| Can a fixed family of moves be put in legal order? | [Profile.schedule](TreeThree/Profile.lean), [Profile.insert](TreeThree/Insertion.lean) and [ProfileTrees.transition](TreeThree/Transition.lean) |
| How long can the tuple and sorted-pair games last? | [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) and [Sorted.pairLower and pairUpper](TreeThree/SortedPairs.lean) |
| Are there explicit upper bounds? | [Horizon.upper](TreeThree/Horizon.lean) takes the smaller of [two arithmetic ceilings](UpperVerified.md) |
| What can we say about the digits? | [Agreement.threeFour](TreeThree/Agreement.lean) and [Agreement.hundredCommon](TreeThree/Hundred.lean) concern the **number of matching trailing digits** of TREE(3) and TREE(4) |

**Draft arguments.** The proposed [single opening](WCompare.md), [sorted triples](SortedPair.md), [alternative interleaving proof](SortedPairGap.md), [further profile arguments](ProfileResearch.md) and [branching counterexample](BranchSplit.md) require review. See the [research log](PROGRESS.md) for the boundary between verified results and conjectural extensions.

## Reproduce the verification

Requirements are Git, Python 3 and [elan](https://github.com/leanprover/elan). The repository pins [Lean 4.19.0](lean-toolchain) and [Mathlib](lake-manifest.json). The first build downloads dependencies. Run from the checkout root.

```sh
git clone https://github.com/donutdan4114/tree-3.git
cd tree-3
. ./env.sh
lake exe cache get
./verify.sh
```

The [verification script](verify.sh) builds the extension, runs [Check.lean](Check.lean), checks the reported axioms of **137 distinct declarations**, then independently checks the opening counts in Python through size 7. A [second test](check_spine.py) checks 97,344 ordered pairs of small spines and 7,488 fork exclusions. The final output includes `Passed 137 axiom checks.` and `Opening counts match through size 7.` The [recorded run](verification.txt) includes all checked theorem statements printed by the driver.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed by the audit. Lean checks the formal statements against their definitions. Reviewers should also check that the definitions match the intended game and that the written explanation matches the theorem.

<details>
<summary>Focused checks, smaller cache download and proof size</summary>

To download only the relevant Mathlib modules on a fresh checkout, use these commands in place of the full cache download.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Combinatorics.SetFamily.KruskalKatona Mathlib.Data.Finset.Sort \
  Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Prime.Defs \
  Mathlib.Algebra.BigOperators.Group.List.Basic
```

To measure the lower-bound proofs and their shared dependencies, run

```sh
mkdir -p work
lake build TreeThree.SpineGap
lake env lean tools/Measure.lean > work/deps.log
head -n 24 work/deps.log
python3 tools/measure.py
```

The ten spine files contain 994 physical lines and 69 explicit theorem declarations. Together with the eight earlier files, the lower-bound proofs span 1,866 physical lines and 126 explicit declarations of theorems or lemmas, including private helpers. They rely on shared results and imported libraries. The [measurement report](tools/counts.txt) separates those categories. Counting lines or generated declarations does not measure mathematical significance.

</details>

## Credit, sources and review

- **Project contact** — Dan Pepin · [danpepin@pm.me](mailto:danpepin@pm.me). Dan initiated the investigation and requested formal verification. OpenAI Codex agents developed the new arguments, code and draft exposition. The new [TeX source](paper/spines.tex) uses a [tree diagram](paper/spine-figure.pdf) and a [counter example](paper/row-example.pdf) generated by [this script](paper/draw_spines.py).
- **Prior work** — The 169 Lean files in [src](src) are unchanged from Geir Barstein's [The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/2612.03285v1), software edition 1.0.0-rc1. See the [upstream citation](upstream/CITATION.cff), [Apache 2.0 license](LICENSE) and [dependency notices](upstream/RIGHTS.md). This project adds [TreeThree](TreeThree), the [aggregate module](TreeThree.lean), verification tools and notes.
- **Further reading** — [Giroux on weak trees](https://arxiv.org/pdf/2601.19658#page=2), [León Sánchez and Ovchinnikov on tuples](https://arxiv.org/pdf/1508.07508#page=3) and their [corrigendum](https://arxiv.org/pdf/1710.07632#page=1), and the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3).

The [upstream archive](https://tree-arithmetic-barstein.barstein.chatgpt.site/) identifies its source snapshot as `9ee5e48e06eb868be19577b70ce8b858c5b86f43`. The SHA-256 of the downloaded `TREE-Lean.zip` is `98c4356f588fc19410d8c2b7b73f00662cb8d592b4a86d3055f067ecbd73a8b1`.

**Reviewers are welcome.** The most useful feedback would be a prior construction attaining this bound or better, a check of the weak-tree indexing and depth argument, or a reproducible build report. Please [open an issue](https://github.com/donutdan4114/tree-3/issues) with the relevant theorem, source or counterexample.
