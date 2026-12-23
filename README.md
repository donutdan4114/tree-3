# TREE(3) bounds in Lean 4

**How long can you keep drawing trees before an earlier one fits inside a later one?** On turn one you can draw one vertex, on turn two you can draw up to two, and so on. With three colours, the longest legal game has length TREE(3). Lean shows that at least one of two explicit openings starts a longest possible game. The local draft also proves three successive increases in the guaranteed number of moves and a tighter method for bounding the maximum. TREE(3) remains unevaluated.

[**Research index and failed approaches**](RESEARCH.md) · [Read the newest lower bounds](Ranks.md) · [See the upper bound](Joint.md) · [Inspect the Lean interval](TreeThree/OpeningCeiling.lean) · [Reproduce the checks](#reproduce-the-verification)

> **Unpublished research snapshot.** OpenAI Codex agents developed the new arguments, Lean code and write-up. Lean checked the formal proofs. Independent human review is pending. There is no ongoing support commitment.

## How much larger is the guarantee?

Take the [first of the three new guarantees](Ranks.md). Build a tower of that many twos. Replace the number with the tower’s value and repeat, once for each move the first guarantee allows. **The second guarantee exceeds the result.** Start over with that second guarantee and the third still beats the result. Lean verifies both comparisons in [Band.distance](TreeThree/BandBound.lean) and [BandTail.distance](TreeThree/BandTail.lean).

The first already exceeds the one in the [earlier six-page paper](paper/spines.pdf). That paper compares the older proof to [Deedlit’s 2013 expression](https://math.stackexchange.com/a/320162) and [our two-depth bound](Goucher.md). The new formulas use a one-colour game maximum. Priority relative to other work remains unresolved.

## How the construction works

Suppose the first vertex is red. Any later red vertex would contain the first tree. That leaves green and blue. Each turn allows another vertex, but every earlier tree rules out some choices.

![In the two-depth construction, moving the blue squares closer to the root prevents an earlier tree from fitting inside a larger one.](paper/marker-depths.svg)

The [earlier construction](paper/markers.pdf) moved blue vertices closer to the root. A path can stretch in an embedding, but it cannot shrink. That lets the larger tree on the right avoid the smaller one.

The [spine construction](Spines.md) puts counters along a path. Removing a blue leaf at the top lets lower levels start over. The [newest construction](Ranks.md) gives each level two counters. One counts leaves and the other counts longer branches. Lowering the second lets an entire group of levels start over with a larger budget. In the formal game, children are unordered, the root may move, and embeddings preserve colours, distinct vertices and lowest common ancestors. See [Friedman’s definition](https://fomarchive.ugent.be/2006-March/010279.html) and the [Lean model](src/FriedmanOrderBridge.lean).

## Continuing the work

The [research index](RESEARCH.md) lists each approach, the result, the evidence and the next test. The [log](PROGRESS.md) records the milestones in order. For the two surviving openings name the remaining colours 0 and 1. In one, play a 0 with a 0 child, then a 0 with two 1 children. In the other, play a 0 with a 1 child, then a chain of three zeros. The first turn in either case was a singleton of the third colour.

**You’re welcome to fork this repository, check the arguments and publish your own findings.** Please maintain follow-up work in your own fork. There’s no need to contact the repository owner or wait for a pull request to be merged.

| Question | Where to start |
| --- | --- |
| Do the definitions match the game? | Compare [the embedding relation](src/proofs/Basic.lean) and [the order model](src/FriedmanOrderBridge.lean) with Friedman’s formulation. Check root movement and the first turn. |
| Does the written argument match Lean? | Compare [the counter argument](Spines.md) with [the depth lemma](TreeThree/SpineShape.lean) and [the restart proof](TreeThree/SpineReset.lean). |
| Is this construction already known? | Check the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3) and related work. State the embedding convention and the size limit on turn one when comparing formulas. |

If you build on this work, identify the commit you checked, credit the original sources and describe any changes. For a paper, verify the mathematics and references independently and disclose the role of AI. Use [The tree-3 project](CITATION.cff) for the software citation. The repository owner initiated the project and makes no claim of mathematical authorship.

<details>
<summary>Exact formulas and comparisons</summary>

Write $w(x)$ for the longest **one-colour** game with a budget of $x+i$ vertices on move $i$. This is the weak tree function in [Goucher's definition](https://cp4space.hatsya.com/2012/12/19/fast-growing-2/). Write $g^{[m]}$ for applying $g$ exactly $m$ times and put $f(m)=w^{[m]}(7)$.

For the spine result preceding the [latest three improvements](Ranks.md), define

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

**Earlier two-depth construction**

$$
f(m)=w^{[m]}(7), \qquad R=f(f(9)+10), \qquad S=f^{[R+3]}(8).
$$

[Goucher's Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) gives the leftmost benchmark. Combining [Goucher.comparison](TreeThree/Goucher.lean) with [Surplus.comparison](TreeThree/Surplus.lean) gives

$$
\boxed{f^{[5]}(8) < S < S+20+w(S+20) \le \mathrm{TREE}(3).}
$$

The [illustrated note](paper/markers.pdf) proves the inequality in three pages. The [proof guide](Goucher.md) includes the opening moves, turn budgets and corresponding Lean declarations. The bound uses a one-colour maximum. A [separate arithmetic lower bound](LowerDesign.md) uses only explicit recursions. We have not established an ordering between those two project bounds.

The [contribution to the Googology register](https://github.com/yhay81/googology/pull/42) targets **Goucher's original fivefold inequality** in that library's own model. The accompanying draft contains the subsequent comparisons.

</details>

## Reproduce the verification

Use Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan). The repository pins [Lean 4.19.0](lean-toolchain) and [Mathlib](lake-manifest.json). Run these commands from the root of the checkout or extracted source archive.

```sh
. ./env.sh
lake exe cache get
./verify.sh
```

The [recorded run](verification.txt) reports `Passed 240 axiom checks.` and `Opening counts match through size 7.` The [driver](verify.sh) builds the Lean extension, runs [Check.lean](Check.lean) and checks the axioms of 240 distinct declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. An [independent Python enumeration](check_opening.py) checks small opening cases. The [spine test](check_spine.py) also checks 97,344 ordered pairs of small trees and 7,488 fork exclusions. The [ranked test](check_band.py) checks 179,776 ordered pairs with 36,799 embeddings.

The [research index](RESEARCH.md) also links three exploratory tests. Run them and check local links with `python3 -B tools/check_research.py` using Python 3.10 or newer. Their results are separate from the Lean proof.

A successful build verifies the formal statements under the definitions in the code. It cannot tell us whether those definitions capture the intended game or whether an earlier paper already proved the result.

<details>
<summary>Focused checks, smaller cache download and proof size</summary>

For a smaller download, replace the cache command above with these two commands.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Combinatorics.SetFamily.KruskalKatona Mathlib.Data.Finset.Sort \
  Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Prime.Defs \
  Mathlib.Algebra.BigOperators.Group.List.Basic
```

These commands measure the lower-bound proofs and their shared dependencies.

```sh
mkdir -p work
lake build TreeThree.BandTail
lake env lean tools/Measure.lean > work/deps.log
head -n 24 work/deps.log
python3 tools/measure.py
```

The latest three increases add 1,881 Lean source lines and 140 explicit theorems or lemmas. The 33 dedicated lower-bound files contain 3,747 physical lines and 266 such declarations, including private helpers. They rely on shared results and imported libraries. The [measurement report](tools/counts.txt) separates those categories. Counting lines or generated declarations does not measure mathematical significance.

</details>

## Other results and open questions

The [results guide](Results.md) covers upper bounds, the remaining optimization problem and what can be proved about the final digits. [PROGRESS.md](PROGRESS.md) distinguishes checked results from proposals.

<details>
<summary>Exact reductions, proof files and unverified ideas</summary>

**What would finish the exact calculation?**

Start on turn 2. Allow every tree containing blue. Allow a green-only tree if it contains either a vertex with at least three children or a vertex with two children that both have descendants. Call the maximum number of moves in this restricted game $P$.

1. [Front.reduction](TreeThree/Front.lean) identifies the next turn as $u=2+P$.
2. [Optimum.exactComb](TreeThree/Optimum.lean) evaluates the next stage for every $u\ge4096$. It processes the remaining combs with at least three forks in descending order of fork count. The [Ackermann recurrence](Results.md#what-can-now-be-evaluated) gives the resulting turn $h$.
3. [Barstein's tower identity](https://hexagonmath.org/pdf/2612.03285v1#page=18) gives $\mathrm{TREE}(3)=4b_{h-3}-1$, where $b_0=2$ and $b_{j+1}=2^{b_j}$.

**Evaluating $P$ is the unresolved step.** A [terminating search](TreeThree/Search.lean) and a [finite product identity](Product.md) encode this kind of optimization. Their computational cost still prevents an evaluation at the required scale.

**Other results**

| Question | Lean declarations and notes |
| --- | --- |
| Can nonbinary one-colour trees be played before binary noncombs? | [BinarySplit.exchange](TreeThree/BinarySplit.lean) for starts at least $2^{999}$ · [proof outline](Noncomb.md) |
| How many opening pairs need consideration? | [OpeningTwo.joint](TreeThree/OpeningTwo.lean) reduces 18 to two, with a common optimum for all stages. The continuations remain unknown. |
| Can a fixed family of moves be put in legal order? | [Profile.schedule](TreeThree/Profile.lean), [Profile.insert](TreeThree/Insertion.lean) and [ProfileTrees.transition](TreeThree/Transition.lean) |
| How long can the tuple and sorted-pair games last? | [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) and [Sorted.pairLower and pairUpper](TreeThree/SortedPairs.lean) |
| Are there explicit upper bounds? | [OpeningCeiling.bounds](TreeThree/OpeningCeiling.lean) refines the [two arithmetic ceilings](UpperVerified.md) using a [shared budget, the opening and the exact endgame](Joint.md) |
| What can we say about the digits? | [Agreement.threeFour](TreeThree/Agreement.lean) and [Agreement.hundredCommon](TreeThree/Hundred.lean) concern the **number of matching trailing digits** of TREE(3) and TREE(4) |

[OpeningFour.split](TreeThree/OpeningFour.lean) verifies the 14 fourth-move cases needed to compare the two openings. In the two-colour upper calculation, [two entries suffice](Joint.md#use-an-optimal-opening-before-taking-the-upper-bound) from a list of 27 including repeats. A strict change in the numerical ceiling remains unproved.

**Draft arguments.** The proposed [single opening](WCompare.md), [sorted triples](SortedPair.md), [alternative interleaving proof](SortedPairGap.md), [further profile arguments](ProfileResearch.md) and [branching counterexample](BranchSplit.md) require review. See the [research log](PROGRESS.md) for the boundary between verified results and conjectural extensions.

</details>

## Sources and attribution

The 169 Lean files in [src](src) are unchanged from Geir Barstein's [The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/2612.03285v1), software edition 1.0.0-rc1. See the [upstream citation](upstream/CITATION.cff), [Apache 2.0 license](LICENSE) and [dependency notices](upstream/RIGHTS.md). This project adds [TreeThree](TreeThree), the [aggregate module](TreeThree.lean), verification tools and notes.

Further reading includes [Giroux on weak trees](https://arxiv.org/pdf/2601.19658#page=2), [León Sánchez and Ovchinnikov on tuples](https://arxiv.org/pdf/1508.07508#page=3) and their [corrigendum](https://arxiv.org/pdf/1710.07632#page=1), and the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3).

The [upstream archive](https://tree-arithmetic-barstein.barstein.chatgpt.site/) identifies its source snapshot as `9ee5e48e06eb868be19577b70ce8b858c5b86f43`. The SHA-256 of the downloaded `TREE-Lean.zip` is `98c4356f588fc19410d8c2b7b73f00662cb8d592b4a86d3055f067ecbd73a8b1`.

[Manuscript source](paper/spines.tex) · [Diagram generator](paper/draw_spines.py) · [Earlier note](paper/markers.tex) · [Proof measurements](tools/counts.txt) · [Software citation](CITATION.cff)
