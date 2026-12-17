# Research log · 17 December 2026

## Status

**TREE(3) is still unevaluated.** The active objective requires an exact evaluation and a checked Lean proof. An unevaluated search and a lower bound each leave that objective open.

## Verified checkpoint 1

The project uses Friedman's convention with moving roots, unordered siblings, one-based size budgets and label-preserving injections that preserve binary meets. The theorem statements live in [TreeThree.lean](TreeThree.lean).

| Result | Evidence |
| --- | --- |
| Rebuilt the dependencies of Barstein's tower identity locally | TREEn.identity and FriedmanOrderBridge.TREE_eq_native |
| Combined three successive optimizations into one restricted maximum | Collapse.height |
| Recognized the permitted shapes by three fixed patterns | Patterns.test_iff |
| Proved termination and correctness of an executable search with a dominance rule | Search.correct and Residual.three |
| Obtained a diagonal Ackermann lower bound on the tower height | TreeThree.Bound.diagonal and TreeThree.diagonal_lower |
| Used lists of combs ending with a three-leaf star in the noncomb stage | Amplify.amplified |
| Proved attainability of the descending sequence of fork counts | TreeThree.Layers.height |
| Combined those constructions into an arithmetic lower bound and a suffix guarantee | TreeThree.lower and TreeThree.suffix |

[Construction.md](Construction.md) gives the formulas. The short bound strictly improves the explicit height floor in [Barstein's Theorem 1.1](https://hexagonmath.org/2612.03285v1). No claim of a best known bound is made.

The verification command was ./verify.sh using Lean 4.19.0. All eight original smoke tests and eight original axiom checks passed. The only reported axioms are propext, Classical.choice and Quot.sound. The latest [verification output](verification.txt) supersedes that run. We rebuilt the dependencies needed by the new theorems. We did not audit every theorem in the author's separate full release.

## Verified checkpoint 2 · fixed fork counts and interleavings

For an m-dimensional sequence with starting sum budget n+1, the exact final budget is A(m+1,n). The lower construction is matched by an upper proof using compression of finite families. See [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean). The proof extends the four-variable approach in the supplied Lean sources to all dimensions.

[Comb.layer and Comb.top](TreeThree/Comb.lean) evaluate every fixed fork count and the largest initially possible layer. [Comb.heightInterval](TreeThree/Comb.lean) gives lower and upper estimates as functions of the earlier clock.

[Interleave.bound](TreeThree/Interleave.lean) pays for each full-dimensional class once, even if lower-dimensional classes are interspersed. It supplies the final hypothesis of [Exchange.postpone](TreeThree/Exchange.lean) for u ≥ 4096, m ≥ 3 and 2m+4 ≤ u. This leaves the odd boundary u=2m+3.

## Verified checkpoint 3 · exact comb endpoint

- [Survivor.project](TreeThree/Survivor.lean) and [Merge.enter](TreeThree/Merge.lean) supply the missing comparison at the odd boundary. [OddBudget.bound](TreeThree/OddBudget.lean) proves that the competing first move cannot be optimal.
- [Optimum.exactComb](TreeThree/Optimum.lean) proves equality for the full game of combs with at least three forks at every starting turn u ≥ 4096. There are no remaining interleaving hypotheses.
- [Agreement.threeFour](TreeThree/Agreement.lean) identifies the exact number of matching trailing digits between TREE(3) and TREE(4) as a power tower. [Agreement.hundredCommon](TreeThree/Hundred.lean) and Agreement.hundredHeight verify the final 100 digits of that count and the height, respectively. See [Results.md](Results.md).
- [Front.reduction](TreeThree/Front.lean) combines the two remaining stages into one game excluding red combs. Front.three eliminates both the comb and terminal games from the search. The remaining input u has not been evaluated.

## Verified checkpoint 4 · stronger lower bound

- [Cascade.sweep](TreeThree/Cascade.lean) plays lists in order of decreasing width. Cascade.full then plays all comb counts down to zero.
- [Bootstrap.restart](TreeThree/Bootstrap.lean) places an arbitrary monochrome history after the protected two-colour opening. Applying it at turn 254 yields a larger lower bound for W. Theorem Bootstrap.floor reuses that larger budget at the next stage.
- [TreeThree.improves and TreeThree.stronger](TreeThree.lean) prove strict improvement over checkpoint 1 and the lower bound for TREE(3). The comparison with other large lower bounds in the literature remains unsettled.

The latest ./verify.sh run passed all ten small tests and 29 axiom checks. [Read the transcript](verification.txt). The checker permits only propext, Classical.choice and Quot.sound. The computational witnesses for small instances do not replace the general proofs.

## Opening analysis and remaining work

[Opening.md](Opening.md) describes reductions to fifteen candidate subgames beginning at turn 4. These are ordinary mathematical arguments. The enumeration in check_opening.py reproduces the three incidence rows and verifies equal size counts through seven vertices. These finite tests do not establish the general replacement arguments. A proposed uniform recolouring failed because lifting a marked branching vertex in the image may change a meet. No verified result assumes that recolouring.

1. Evaluate u. One route is to work with the opening reductions for the two-pattern game in Front. Another is to resolve the two-colour and noncomb games separately.
2. Extend the explicit lower bounds by allowing more complex data at each entry of a list and more than one type of terminal marker. Check size accounting and reflection under meet-preserving embeddings.
3. Compare with published and unpublished bounds before claiming novelty. Replay the exact proof if an evaluation is found.

The source snapshot excludes downloaded tools, dependency caches and build products.
