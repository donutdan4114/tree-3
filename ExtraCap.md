# Reserving one extra turn in a Trim upper calculation

## Status

Five Lean files prove a local strict improvement in the residual calculation. They do **not** yet prove a smaller upper bound for TREE(3). The key is to reserve a move in the relaxed game until just before the all-green suffix. This lets that whole suffix start with one more vertex of allowance.

Write `u = TREEn.u 0`. The target is

```
Bracket.score (u+1) ≤ PayloadBound.limit.
```

By `Bracket.inverse` this would give `u+1 ≤ PayloadBound.top`. The current final score ceiling could then drop from `score top` to `score (top-1)`. The target here concerns the three estimates in the previous limit. The [turn-six interval](TreeThree/FourInterval.lean) takes a further minimum with a fourth estimate, so improving that interval by this method also requires handling the fourth case. A gain in one alone need not change it.

## Verified mechanism

[ExtraCap.jump](TreeThree/ExtraCap.lean) is a sufficient condition at a cut of an expression code. The old move costs at most the current allowance in the applications. Its residual code must admit representatives of all survivors that reflect comparisons and do not increase costs. Suppose an extra term fits on the next turn. If no represented earlier move embeds into it, and it embeds into no represented later move, insert it at that break. The later list in this theorem is allowed to **use the extra turn already**. This matters when trying to replay a longer endgame. A proof that only increases the total length by one would be insufficient.

[ExtraCap.branching](TreeThree/ExtraCapTree.lean) constructs such a term for any code `tree unit [a]` when the current move has a green root and at least two children. List a marked child first. The residual grammar has a slot for zero retained children and a slot for one. The two-vertex green chain can be written in the second slot with a retained green leaf. Its cost is two.

* Every earlier survivor must fail to embed into the two-vertex green chain. A tree containing a terminal satisfies this exclusion when the terminal and green node tags differ.
* For each later survivor require a green root at which the first source child embeds into no child. The encoding can then put every arm in the label of slot zero, leaving no retained child. The reserved slot-one term can neither match this root nor descend into a child.

The proof uses the same comparison-reflecting relation for the reserved term and the represented earlier trees. It makes a special choice of representatives for the later ones. Reflection alone would not force that choice.

[ExtraCap.forest](TreeThree/ExtraCap.lean) handles the corresponding event in a bag of trees. After the first arm matches, Trim retains the entire tree grammar for that successful coordinate. Put an affordable witness into the coordinate such that the first arm cannot enter it, and leave the remaining forest empty. No actual successful match can enter this witness. All later bags with no match of the first arm use the other sum tag.

[ExtraCap.chain](TreeThree/ExtraCapForest.lean) permits arbitrarily many singleton bags before that branching bag. Each singleton cut changes the arm grammar. The proof transports the witness, all remaining arms and all required noncomparisons through every such change. The suffix allowance is again one larger.

[ExtraCap.rootOne](TreeThree/ExtraCapWrap.lean) exposes the bag calculation after an initial green unary cut. The resulting expression retains a sum of the old terminal labels and a unit paired with a bag of residual trees. The other lemmas in this module cover terminal label cuts, one unit of root cost, and a complete sequence of left-side moves before a right-side game.

[ExtraCap.interleave](TreeThree/ExtraCapSum.lean) keeps the original turn order even when terminal labels are interspersed among singleton bags. It takes a sum of terminals on the left and bags of trees on the right. Until the first marked branching bag, each move is either a terminal or a singleton bag whose arm cannot enter the witness or any arm of the final suffix. The same exclusion is required of the first arm of the branching bag. From then until the reserved turn, the only conditions are validity, affordability and the usual forbidden comparisons. The companion lemma `eraseUnit` compares this sum to the unit-paired form given by `rootOne`.

## Remaining connections

1. Apply the local results to an optimal marked prefix with a branching green root. [MustPlay.colour](TreeThree/MustPlay.lean) forces all fifteen fourth-move alternatives into the colour block, providing branching candidates. Choose the first such root and order a marked child first. The abstract forest theorem requires this chosen order.
2. Connect root histories to the local calculation. For each initial terminal root, apply `terminal` with the label cut and replace all remaining occurrences of terminal labels by their representatives. The old terminal root was forbidden everywhere in every survivor, so each occurrence is eligible. At the first green root, apply `branching` directly if the root branches. Otherwise use `rootOne` and map each subsequent terminal to a left label and each green root to a right bag of child representatives. Each child must avoid the first unary arm, since a match would accept that entire unary root. Use the image of the green leaf as the cheap witness. This argument still needs a Lean transfer theorem. The tagged histories themselves are already handled by `interleave`.
3. Transfer the prefix, a maximal nonbinary block and a maximal binary noncomb block into each starting grammar. Supply a fresh optimal comb suffix starting at `u+1`. Verify the cross exclusions and the shifted length in the three codes used by [PayloadBound](TreeThree/PayloadBound.lean). The starting allowances are 1 for the unrestricted three-colour code, 4 for the fork code and 5 for the payload code.

Build the whole local chain with `. ./env.sh; LEAN_NUM_THREADS=2 lake build TreeThree.ExtraCapSum`.
