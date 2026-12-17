# TREE(3) research

**Open.** The exact value remains unevaluated. This repository contains Lean 4 proofs of lower bounds, an exact reduction to a smaller search and proposals for evaluating part of that search. See [the research log](PROGRESS.md) for verification status.

## Problem and convention

At turn i choose a nonempty rooted tree with at most i vertices, each bearing one of three colours. A move is illegal if an earlier tree embeds into it by a colour-preserving injection that preserves the greatest common ancestor of every pair. The image of the root can move. Sibling order is irrelevant. TREE(3) is the maximum legal length.

The [order definition](src/FriedmanOrderBridge.lean) is connected by a Lean proof to the [meet-table model](src/proofs/Basic.lean). The target in the main theorem is FriedmanOrderBridge.TREE 3.

## Results

- [Construction](Construction.md) gives two purely arithmetic lower bounds. The larger construction packs ordered lists of combs into the noncomb stage and then plays every initially affordable fork count in descending order. See [the main Lean statements](TreeThree.lean).
- [Collapse](TreeThree/Collapse.lean) combines the three consecutive restricted maxima of Barstein §8 into a single maximum. For three colours, remove the opening singleton. Call the remaining colours blue and red. At turn 2 start a game allowing exactly those trees that have a blue vertex or whose uncoloured shape contains at least one of three patterns. These are a three-leaf star, a fork with two arms of length two, and a pure comb with three forks. If the restricted length is P then the tower height is P+2.
- [Exact](TreeThree/Exact.lean) gives a total executable version of the resulting formula. The program searches only the smaller game. It would still be infeasible to run to completion. No numerical evaluation is inferred from its termination proof.
- [CombUpper](CombUpper.md) bounds the height as a function of the earlier clock. [FourFork](FourFork.md) and [TopLayers](TopLayers.md) give a proposed matching upper bound for the comb stage. Their optimality claims are separate from the Lean lower bound.

### Why the reduction works

The three existing optimal blocks concatenate to a legal play in the restricted family. Conversely any restricted play can be followed by the entire reserved red endgame of combs with at most two forks. No earlier tree can enter such a comb. If the restricted play were longer than the combined three blocks, the same endgame could start later and yield a strict improvement, contradicting optimality.

[Alphabet](TreeThree/Alphabet.lean) enumerates meet tables up to a given size and checks embeddings by enumerating injections. [Patterns](TreeThree/Patterns.lean) recognizes the three excluded shapes. [Search](TreeThree/Search.lean) discards a choice whenever it embeds in a strictly larger affordable choice. Replacing it by that choice keeps all legal continuations. The existence proof for the maximum supplies the decreasing measure for termination and is erased when executing.

## Reproduce

Lean 4.19.0 and Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b are pinned. With the dependencies present, run the following command from the repository root.

    ./verify.sh

The script builds TreeThree, runs [Check.lean](Check.lean) on small cases and checks the declared axiom dependencies. It accepts only propext, Classical.choice and Quot.sound. Python 3 is used for the log check. On the original machine env.sh selects a project-local Lean installation. The toolchain and build cache are excluded from Git.

For a fresh checkout use the pinned toolchain via elan. To fetch the relevant Mathlib cache with the Lean interpreter, use the following commands.

    . ./env.sh
    lake build Cache.Main
    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Combinatorics.SetFamily.KruskalKatona Mathlib.Data.Finset.Sort Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Prime.Defs
    ./verify.sh

## Sources and attribution

The unmodified src directory comes from Geir Barstein, [The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/2612.03285v1), 17 December 2026, software edition 1.0.0-rc1, source snapshot 9ee5e48e06eb868be19577b70ce8b858c5b86f43. The [author's project page](https://tree-arithmetic-barstein.barstein.chatgpt.site/) distributes the proof sources under Apache 2.0. The downloaded TREE-Lean.zip SHA-256 is 98c4356f588fc19410d8c2b7b73f00662cb8d592b4a86d3055f067ecbd73a8b1. The preprint reports AI assistance and pending independent human review. See [the source citation](upstream/CITATION.cff) and [license](LICENSE).

The files in TreeThree/ and the repository root extend the imported proof. The Lake configuration adds the new library. These research notes and extensions were developed using Codex agents. Originality relative to all published or unpublished work is unestablished.

- [Friedman, Finite forms of Kruskal's theorem](https://fomarchive.ugent.be/2006-March/010279.html) gives the labelled game.
- [León Sánchez and Ovchinnikov, Proposition 2.3](https://arxiv.org/pdf/1508.07508#page=3) gives the tuple bound used in the paper arguments. See the [corrigendum](https://arxiv.org/pdf/1710.07632#page=1).
- [Googology's index of Goucher's iterated weak-tree lower bound](https://googology.org/papers/goucher/) provides context on other lower-bound methods. The comparison in this repository is specifically with the explicit tower-height floor in Barstein's preprint.
