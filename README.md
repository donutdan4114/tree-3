# TREE(3) research

**The exact evaluation remains open.** [The comparison with Goucher](Goucher.md) gives the main externally benchmarked advance. [Verified results](Results.md) explains the arithmetic evaluation of the entire comb stage, the improved lower bound, and what remains. [Progress](PROGRESS.md) tracks the Lean proofs and the separate paper arguments.

## Problem and convention

At turn i choose a nonempty rooted tree with at most i vertices, each bearing one of three colours. A move is illegal if an earlier tree embeds into it by a colour-preserving injection that preserves the greatest common ancestor of every pair. The image of the root can move. Sibling order is irrelevant. TREE(3) is the maximum legal length.

The [order definition](src/FriedmanOrderBridge.lean) is connected by a Lean proof to the [meet-table model](src/proofs/Basic.lean). The target in the main theorem is FriedmanOrderBridge.TREE 3.

## Results

| Checked result | Lean source |
| --- | --- |
| Strict improvement over Goucher’s five iterations | [Goucher.comparison](TreeThree/Goucher.lean) |
| Two arithmetic upper bounds | [Horizon.upper](TreeThree/Horizon.lean) |
| Exact finite product identity, with the search encoded in the product | [Horizon.packed](TreeThree/Horizon.lean) |
| Exact tuple length for every dimension | [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) |
| Fixed fork count and largest initially affordable layer | [Comb.layer and Comb.top](TreeThree/Comb.lean) |
| Exact comb endpoint for every starting turn at least 4096 | [Optimum.exactComb](TreeThree/Optimum.lean) |
| Common decimal suffix length of TREE(3) and TREE(4) is a pure tower | [Agreement.threeFour](TreeThree/Agreement.lean) |
| Final 100 digits of that length and the tower height | [Agreement.hundredCommon and Agreement.hundredHeight](TreeThree/Hundred.lean) |
| Stronger arithmetic bound with strict comparison | [TreeThree.stronger and TreeThree.improves](TreeThree.lean) |
| Repeated use of a history as marker data and strict improvement over the previous bound | [MarkerLift.growth](TreeThree/MarkerLift.lean), [TreeThree.stronger₃ and TreeThree.improves₃](TreeThree.lean) |
| Optimal separation of nonbinary and binary trees | [BinarySplit.exchange](TreeThree/BinarySplit.lean) |
| A common optimum among 18 opening pairs for all clocks | [OpeningLift.witness](TreeThree/OpeningLift.lean) |
| Reduction of the remaining input to one two-colour game and a total search | [Front.reduction and Front.three](TreeThree/Front.lean) |

[Construction.md](Construction.md) and [LowerDesign.md](LowerDesign.md) give the arithmetic bounds. [Noncomb.md](Noncomb.md) explains binary exchange. [CombUpper.md](CombUpper.md) covers starts as low as nine. [FourFork.md](FourFork.md) and [TopLayers.md](TopLayers.md) explain the exact evaluation. [Opening.md](Opening.md), [WOpening.md](WOpening.md) and [WCompare.md](WCompare.md) give proposed further reductions. The single-opening conclusion remains unverified. [Degree.md](Degree.md) proposes a refinement for larger degrees. [UpperResearch.md](UpperResearch.md) gives a separate upper-bound argument. See [UpperVerified.md](UpperVerified.md) for the verified variant and [Product.md](Product.md) for its application to the product identity.

## The two searches

[Collapse.height](TreeThree/Collapse.lean) and [Residual.three](TreeThree/Exact.lean) express the height directly. After removing the opening singleton, allow any tree with a blue vertex or an all-red tree containing one of three patterns. The patterns are a three-leaf star, a fork with two arms of length two, and a pure comb with three forks.

[Front.three](TreeThree/Front.lean) removes the third pattern. This shorter game gives the input to the arithmetic comb calculation. A history in the shorter game can be followed by any block of red combs. A better prefix than the combined colour and noncomb stages would improve the known optimal history after adjoining the reserved combs. Both searches are infeasible to run to completion.

[Alphabet](TreeThree/Alphabet.lean) enumerates meet tables up to a given size and checks embeddings by enumerating injections. [Patterns](TreeThree/Patterns.lean) recognizes the three excluded shapes. [Search](TreeThree/Search.lean) discards a choice whenever it embeds in a strictly larger affordable choice. Replacing it by that choice keeps all legal continuations. The existence proof for the maximum supplies the decreasing measure for termination and is erased when executing.

## Reproduce

Lean 4.19.0 and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b are pinned. With the dependencies present, run the following command from the repository root.

    ./verify.sh

The script builds TreeThree, runs [Check.lean](Check.lean) on small cases and checks the declared axiom dependencies. It accepts only propext, Classical.choice and Quot.sound. Python 3 is used for the log check. On the original machine env.sh selects a project-local Lean installation. The toolchain and build cache are excluded from Git.

For a fresh checkout use the pinned toolchain via elan. To fetch the relevant Mathlib cache with the Lean interpreter, use the following commands.

    . ./env.sh
    lake build Cache.Main
    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Combinatorics.SetFamily.KruskalKatona Mathlib.Data.Finset.Sort Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Prime.Defs Mathlib.Algebra.BigOperators.Group.List.Basic
    ./verify.sh

## Sources and attribution

The unmodified src directory comes from Geir Barstein, [The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/2612.03285v1), 17 December 2026, software edition 1.0.0-rc1, source snapshot 9ee5e48e06eb868be19577b70ce8b858c5b86f43. The [author's project page](https://tree-arithmetic-barstein.barstein.chatgpt.site/) distributes the proof sources under Apache 2.0. The downloaded TREE-Lean.zip SHA-256 is 98c4356f588fc19410d8c2b7b73f00662cb8d592b4a86d3055f067ecbd73a8b1. The preprint reports AI assistance and pending independent human review. See [the source citation](upstream/CITATION.cff) and [license](LICENSE).

The files in TreeThree/ and the repository root extend the imported proof. The Lake configuration adds the new library. These research notes and extensions were developed using Codex agents. Originality relative to all published or unpublished work is unestablished.

- [Friedman, Finite forms of Kruskal's theorem](https://fomarchive.ugent.be/2006-March/010279.html) gives the labelled game.
- [León Sánchez and Ovchinnikov, Proposition 2.3](https://arxiv.org/pdf/1508.07508#page=3) gives the tuple bound used in the paper arguments. See the [corrigendum](https://arxiv.org/pdf/1710.07632#page=1).
- [Googology's index of Goucher's iterated weak-tree lower bound](https://googology.org/papers/goucher/) provides context on other lower-bound methods. See [Goucher, Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) and [Giroux, Definitions 3–4](https://arxiv.org/pdf/2601.19658#page=2) for the benchmark and indexing convention.
