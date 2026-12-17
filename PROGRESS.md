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

The verification command was ./verify.sh using Lean 4.19.0. All eight smoke tests and eight axiom checks passed. The only reported axioms are propext, Classical.choice and Quot.sound. See [verification output](verification.txt). We rebuilt the dependencies needed by the new theorems. We did not audit every theorem in the author's separate full release.

## Paper arguments and failed approaches

- [CombUpper.md](CombUpper.md) gives an upper bound in terms of the unknown noncomb endpoint u by padding the final run and applying the fixed-degree tuple theorem.
- [FourFork.md](FourFork.md) and [TopLayers.md](TopLayers.md) propose an exact evaluation of the comb stage from u. A second agent reviewed both arguments. Only the lower-bound direction is checked in Lean. The prediction for the suffix of the height is conditional.
- A proposed recolouring to replace the monochromatic two-node opening failed. Lifting a marked branching vertex in the image may change a meet. No verified result here assumes this replacement.

## Remaining work

1. Prove the matching upper bound for the comb stage. A first milestone is the sharp controlled tuple upper bound in arbitrary dimension, extending the small-dimensional development in src.
2. Resolve the earlier monochrome noncomb and two-colour games, or find a different evaluation of the single restricted maximum. Replacing either game by another unknown maximum leaves the problem open.
3. Compare growth with the strongest literature bounds before making any priority claim. Replay the final proof and inspect its axiom dependencies.

The source snapshot excludes downloaded tools, build products and dependency caches.

## Opening analysis

[Opening.md](Opening.md) gives an ordinary mathematical reduction to 16 candidate subgames beginning at turn 4. It also explains why the proposed uniform recolouring fails. The independent enumeration in check_opening.py reproduces all three incidence rows and verifies equal size counts through seven vertices. These finite tests do not certify the two replacement arguments in Lean.
