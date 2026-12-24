# TREE(3) bounds in Lean 4

**Both openings reach the same maximum.** Lean proves there are exactly two ways to play the first nine turns of a longest game, up to renaming colours and vertices. We also proved a [strictly smaller upper bound](Ceiling.md). **The exact value of TREE(3) remains open.**

In Friedman's game you draw a tree on each turn, using three colours. On turn $i$ you can use at most $i$ vertices. No earlier tree may fit inside a later tree. The greatest possible number of turns is TREE(3). A **lower bound** guarantees you can play that long. An **upper bound** guarantees you cannot play longer.

> **Research in progress.** OpenAI Codex agents developed the new arguments, Lean code and write-up. The formal proofs pass the [recorded checks](verification.txt). Independent human review and comparisons with prior work are incomplete. We make no claim of priority.

[Research index and failed approaches](RESEARCH.md) · [Latest lower bound](Pure.md) · [Combined Lean theorem](TreeThree/TwinInterval.lean) · [Upper bound](Ceiling.md) · [Opening proof](Nine.md) · [Reproduce the checks](#reproduce-the-verification)

## What does a longest game look like?

Read either row from left to right. **Your only choice through turn nine comes on turn four.** Pick the fork or the path. On turn nine, put two copies of the one you passed up under a new green root. Both choices allow a longest game.

![The two optimal openings through turn nine. The fork leads to two paths, and the path leads to two forks.](paper/nine.svg)

[Lean rules out every other opening](TreeThree/Ninth.lean) and [proves that both rows occur](TreeThree/TwinFinal.lean). A [separate count](tools/ninth.py) finds 32 candidates per row after imposing size nine and the required pattern. The proof eliminates 31 in each row without relying on that count.

**Why do they tie?** After turn nine, look at the stretch of play in which every tree still contains blue. In a longest game, all trees containing the unused pattern come first. In this part we can exchange the two patterns without changing how many trees fit. The next part is identical for both openings. [The proof guide](Nine.md) explains why this works even though swapping patterns can fail in a general legal game.

**There are exactly two ways to play the last $3(N+1)/4$ turns**, counting tree shapes for a fixed final colour, where $N=\mathrm{TREE}(3)$. [The count is verified in Lean](TwoCoordinates.md). On turn $(N-1)/2$ the tree is a root with two leaves. The last $(N+1)/2$ trees are paths of the same colour. They start at $(N+1)/2$ vertices and lose exactly one vertex each turn, ending with a singleton. [Why the ending is forced](Phases.md).

## How much did the bounds improve?

The [current lower bound](Pure.md) exceeds $2^{999}+4$ levels of repeated power towers applied to our [preceding lower bound](Hyper.md) $L$. Each level repeats the whole rule below it.

1. Start with a rule $R_0$. Given $x$, build a power tower of $x+1$ twos. For example, $R_0(3)=2^{2^{2^2}}=65{,}536$.
2. Make a stronger rule $R_1$. Start at $x$ and use $R_0$ exactly $x$ times, feeding each result into the next calculation. Even $R_1(3)$ needs a tower of 65,537 twos on its **second** step.
3. Repeat that recipe to make $R_2$, then $R_3$, and so on. Each new rule uses the one before it as many times as its starting number. Go up to level $2^{999}+4$ and start that rule at $L$.

[Twin.interval](TreeThree/TwinInterval.lean) combines the lower and upper comparisons.

$$
L+R_{2^{999}+4}(L)<L_{\rm new}\le\mathrm{TREE}(3)\le U_{\rm new}.
$$

The number $2^{999}+4$ counts levels in the comparison. It has 301 decimal digits. The [full theorem](Pure.md) goes up to a level set by an earlier tree construction. Both lower bounds use a one-colour game maximum. We cannot estimate what fraction of TREE(3) the new bound reaches.

**How far did the upper bound fall?** Take the [new upper bound](Ceiling.md). Apply $R_1$ repeatedly, feeding each result back in. Even after $\lfloor M/8\rfloor$ applications, the result is below the [previous upper bound](Inversion.md). Here $M$ is itself an explicit upper estimate, at least $\mathrm{TREE}(3)+6$. This measures the improvement between our two estimates. We still do not know how close either is to the answer.

The [three earlier ranked guarantees](Ranks.md) already exceed the one in the [six-page paper](paper/spines.pdf). That paper compares the older proof to [Deedlit’s 2013 expression](https://math.stackexchange.com/a/320162) and [our two-depth bound](Goucher.md). The new formulas use a one-colour game maximum. Priority relative to other work remains unresolved.

## How the construction works

Suppose the first vertex is red. Any later red vertex would contain the first tree. That leaves green and blue. Each turn allows another vertex, but every earlier tree rules out some choices.

![In the two-depth construction, moving the blue squares closer to the root prevents an earlier tree from fitting inside a larger one.](paper/marker-depths.svg)

The [earlier construction](paper/markers.pdf) moved blue vertices closer to the root. A path can stretch in an embedding, but it cannot shrink. That lets the larger tree on the right avoid the smaller one.

The [spine construction](Spines.md) puts counters along a path. Removing a blue leaf at the top lets lower levels start over. The [ranked construction](Ranks.md) gives each level two counters. One counts leaves and the other counts longer branches. Lowering the second lets an entire group of levels start over with a larger budget. The [guard construction](Guard.md) adds branches whose heights allow many independent restarts. The [fan construction](FanGuard.md) varies the number of blue leaves at their ends. Reducing that number permits the whole earlier process to restart. The [spare-branch proof](SafeBoost.md) runs an entire smaller game inside a spare branch. Every move there earns one more vertex of initial allowance when the next stage starts.

The [nested construction](Hyper.md) lets one of these smaller games run further games of its own. A branching pattern reserved by the outer game stays absent from the inner ones. Lean proves that this works at every depth up to the starting length supplied by the earlier construction.

The [new proof](Pure.md) fits a whole one-colour game into a side branch before those nested games start. Just three of the extra turns already pay for four more applications of the deepest rule. The first covers the old lower bound. The other three give the comparison above.

In the formal game, children are unordered, the root may move, and embeddings preserve colours, distinct vertices and lowest common ancestors. See [Friedman’s definition](https://fomarchive.ugent.be/2006-March/010279.html) and the [Lean model](src/FriedmanOrderBridge.lean).

## Continuing the work

The [research index](RESEARCH.md) lists each approach, result, evidence and next test. The [log](PROGRESS.md) records milestones in order. [Lean rules out 13 of the 15 four-vertex choices on turn four](TreeThree/DTwo.lean) in the restricted colour game. Yet [all 15 must be played](TreeThree/MustPlay.lean) before the final one-colour phase. [Every full optimum](TreeThree/Forced.lean) attains that restricted maximum before turning permanently green. After turn 4, [a long stretch of moves must contain the other candidate as a pattern](Fifth.md). Switching those candidates can change an embedding in either direction. [Two small examples](Seven.md#why-exchanging-the-two-patterns-fails) show why. The new [tie and phase decomposition](Nine.md) leave three lengths to calculate.

**You’re welcome to fork this repository, check the arguments and publish your own findings.** Please maintain follow-up work in your own fork. There’s no need to contact the repository owner or wait for a pull request to be merged.

| Question | Where to start |
| --- | --- |
| Do the definitions match the game? | Compare [the embedding relation](src/proofs/Basic.lean) and [the order model](src/FriedmanOrderBridge.lean) with Friedman’s formulation. Check root movement and the first turn. |
| Does the written argument match Lean? | Compare [the proof guide](Pure.md) with [the insertion](TreeThree/WidePure.lean), [iteration counts](TreeThree/PureBudget.lean) and [final theorem](TreeThree/PureFinal.lean). |
| Is this construction already known? | Check the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3) and related work. State the embedding convention and the size limit on turn one when comparing formulas. |

If you build on this work, identify the commit you checked, credit the original sources and describe any changes. For a paper, verify the mathematics and references independently and disclose the role of AI. Use [The tree-3 project](CITATION.cff) for the software citation. The repository owner initiated the project and makes no claim of mathematical authorship.

<details>
<summary>Historical formulas and comparisons for earlier constructions</summary>

Write $w(x)$ for the longest **one-colour** game with a budget of $x+i$ vertices on move $i$. This is the weak tree function in [Goucher's definition](https://cp4space.hatsya.com/2012/12/19/fast-growing-2/). Write $g^{[m]}$ for applying $g$ exactly $m$ times and put $f(m)=w^{[m]}(7)$.

For the spine result preceding the [ranked improvements](Ranks.md), define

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

The [recorded run](verification.txt) reports `Passed 1370 axiom checks.` and `Opening counts match through size 7.` The [driver](verify.sh) builds the Lean extension, runs [Check.lean](Check.lean) and checks the axioms of 1,370 distinct declarations. The driver also checks for an explicit report when Lean uses no axioms. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. An [independent Python enumeration](check_opening.py) checks small opening cases. The [spine test](check_spine.py) also checks 97,344 ordered pairs of small trees and 7,488 fork exclusions. The [ranked test](check_band.py) checks 179,776 ordered pairs with 36,799 embeddings.

The [research index](RESEARCH.md) also links exploratory tests. Run them and check local links with `python3 -B tools/check_research.py` using Python 3.10 or newer. Their results are separate from the Lean proof.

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
lake build TreeThree.PureFinal
lake env lean tools/Measure.lean > work/deps.log
head -n 24 work/deps.log
python3 tools/measure.py
```

The 112 dedicated files for the direct lower bounds and comparisons contain 12,453 physical lines and 967 explicit theorems or lemmas, including private helpers. The ninth-move and tie proofs span 4,331 lines in 38 files including the earlier size argument. The new upper bound and combined interval span 562 lines in four files. These proofs rely on shared results and imported libraries. The [measurement report](tools/counts.txt) separates those categories. Counting lines or generated declarations does not measure mathematical significance.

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
| How many opening pairs need consideration? | [Forced.three](TreeThree/Forced.lean) forces one pair on turns 2 and 3 and leaves two possible shapes on turn 4. |
| Can a fixed family of moves be put in legal order? | [Profile.schedule](TreeThree/Profile.lean), [Profile.insert](TreeThree/Insertion.lean) and [ProfileTrees.transition](TreeThree/Transition.lean) |
| How long can the tuple and sorted-pair games last? | [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) and [Sorted.pairLower and pairUpper](TreeThree/SortedPairs.lean) |
| Are there explicit upper bounds? | [Twin.interval](TreeThree/TwinInterval.lean) uses an [extra move in an upper estimate](Ceiling.md) to lower the ceiling again. |
| What can we say about the digits? | [Agreement.threeFour](TreeThree/Agreement.lean) and [Agreement.hundredCommon](TreeThree/Hundred.lean) concern the **number of matching trailing digits** of TREE(3) and TREE(4) |

[OpeningFour.split](TreeThree/OpeningFour.lean) reduces the comparison of D with E to 14 cases after E. [OpeningOne.gap](TreeThree/OpeningOne.lean) proves D wins that comparison in the colour game. The [two-colour upper calculation](Joint.md#one-branch-after-the-optimal-opening) now uses just one of 27 entries, counted with repeats. The [spare-turn proof](ExtraCap.md) gives a strict reduction compared with the later four-label estimate.

**Draft arguments.** The proposed [sorted triples](SortedPair.md), [alternative interleaving proof](SortedPairGap.md), [further profile arguments](ProfileResearch.md) and [branching counterexample](BranchSplit.md) require review. See the [research log](PROGRESS.md) for the boundary between verified results and conjectural extensions.

</details>

## Sources and attribution

The 169 Lean files in [src](src) are unchanged from Geir Barstein's [The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/2612.03285v1), software edition 1.0.0-rc1. See the [upstream citation](upstream/CITATION.cff), [Apache 2.0 license](LICENSE) and [dependency notices](upstream/RIGHTS.md). This project adds [TreeThree](TreeThree), the [aggregate module](TreeThree.lean), verification tools and notes.

Further reading includes [Giroux on weak trees](https://arxiv.org/pdf/2601.19658#page=2), [León Sánchez and Ovchinnikov on tuples](https://arxiv.org/pdf/1508.07508#page=3) and their [corrigendum](https://arxiv.org/pdf/1710.07632#page=1), and the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3).

The [upstream archive](https://tree-arithmetic-barstein.barstein.chatgpt.site/) identifies its source snapshot as `9ee5e48e06eb868be19577b70ce8b858c5b86f43`. The SHA-256 of the downloaded `TREE-Lean.zip` is `98c4356f588fc19410d8c2b7b73f00662cb8d592b4a86d3055f067ecbd73a8b1`.

[Manuscript source](paper/spines.tex) · [Diagram generator](paper/draw_spines.py) · [Earlier note](paper/markers.tex) · [Proof measurements](tools/counts.txt) · [Software citation](CITATION.cff)
