# TREE(3) research log

The [research index](RESEARCH.md) groups attempts by question, including failed ideas, their limitations and the next test. This log follows the order of discovery.

## Status

**TREE(3) is still unevaluated.** The long-term objective is an exact evaluation with a checked Lean proof. [Turn twelve](Twelve.md) is forced in both optimal rows. It begins a longest one-colour game. [The exact length of that block](WeakOpening.md) is now verified as 844,424,930,131,960. [The transition](TreeThree/WeakBlock.lean) fixes two consecutive sizes in every optimum. [The latest interval](NestBound.md) raises the lower end while keeping the [smaller upper bound](Shift.md). The [first fourteen triples](Sector.md) share a common frame with two possible side patterns and two unresolved branches. The strict pair game splits into two optimal regions after six pairs. [Two independently optimal games](MarkedBlock.md) follow the first two moves.

**Resumed on the destination Mac on 24 December 2026 UTC.** The earlier pause followed checkpoints 77 and 78. See [checkpoint 79](#verified-checkpoint-79--a-preliminary-game-inside-three) and the [new research entries](RESEARCH.md#o--which-opening-can-attain-the-optimum).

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

## Verified checkpoint 5 · opening pairs and binary exchange

- [Pairs.cover](TreeThree/Pairs.lean) and [Opening.optimal](TreeThree/Opening.lean) replace every legal opening on turns 2 and 3 by one of 18 pairs without losing the suffix. The small finite tests here run in the Lean kernel.
- [BinarySplit.exchange](TreeThree/BinarySplit.lean) proves that nonbinary terms can precede all binary noncombs in an optimum from any turn at least 2^999. The proof uses the three families and replay argument described in [Noncomb.md](Noncomb.md).
- [OpeningLift.reduction](TreeThree/OpeningLift.lean) gives the new intermediate endpoint v by a single forbidden red pattern. OpeningLift.joint proves that an optimal pair for W also attains v, u, h and TREE(3). It is sufficient to resolve the choice of opening for W.

## Verified checkpoint 6 · repeated markers

- [Marker.reflect](TreeThree/Marker.lean) and [MarkerProduct.product](TreeThree/MarkerProduct.lean) show how a four-child marker forces the two pieces of a tree to compare separately.
- [MarkerGrowth.dominates](TreeThree/MarkerGrowth.lean) gives a growth estimate for each depth. [MarkerLift.history](TreeThree/MarkerLift.lean) and MarkerLift.marked realize the iteration using an earlier history as the whole supply of markers. See [LowerDesign.md](LowerDesign.md) for the arithmetic recurrence.
- [MarkerBound.highFloor](TreeThree/MarkerBound.lean) exceeds the earlier floor on u already at v. [TreeThree.improves₃ and TreeThree.stronger₃](TreeThree.lean) prove strict improvement over checkpoint 4 and the new lower bound for TREE(3).
- [Upper.wf](TreeThree/UpperOrder.lean) and [Upper.B_upper](TreeThree/UpperBound.lean) verify termination and a conditional length theorem. The remaining hypothesis requires an encoding of every legal suffix in a smaller expression. This is not yet an unconditional Lean bound for TREE(3).

## Verified checkpoint 7 · upper bounds and product identity

- [Upper.descent](TreeThree/UpperDescent.lean) supplies the missing semantic proof for checkpoint 6. [UpperBridge](TreeThree/UpperBridge.lean) reflects the three-colour trees into this system. [UpperCollapse](TreeThree/UpperCollapse.lean) reflects the two-colour suffix from turn 3. [Horizon.upper](TreeThree/Horizon.lean) verifies the smaller of the two arithmetic bounds. The exact definitions appear in [UpperVerified.md](UpperVerified.md).
- [Horizon.packed](TreeThree/Horizon.lean) verifies an unconditional finite product identity. [Product.md](Product.md) explains how the product counts compatible choices. Evaluating its largest occupied score remains computationally infeasible. It does not meet the exact-evaluation criterion.

## Verified checkpoint 8 · improvement over a published comparison

- [Goucher.comparison](TreeThree/Goucher.lean) improves the five iterations in [Goucher, Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) to f(f(8))+1 iterations on the same input. See [the construction and conventions](Goucher.md). The result uses one-colour maxima, unlike the arithmetic bound in checkpoint 6. No ordering of these two project bounds has been assumed.
- The first attempted schedule contained an early six-marker tree which could enter a later block. The verified version uses the four blocks of GoucherStart.early. Every transition decreases the long-marker count or, at equal long-marker count, decreases the total count.
- [Verification transcript](verification.txt) records 90 successful axiom checks and a successful build with Lean 4.19.0. Check.lean includes 12 small tests, two of them for the product formula. UpperBound.lean contains four additional computations. The checker permits only propext, Classical.choice and Quot.sound.

## Checkpoint 9 · paused at user request

TREE(3) remains unevaluated. At this checkpoint the full verification transcript covered checkpoint 8. The following additional modules built successfully in separate Lean runs. To check these targets independently, run `lake build TreeThree.Transition TreeThree.SortedPairs` in the project environment.

- [Profile.schedule](TreeThree/Profile.lean) gives a necessary and sufficient counting criterion for scheduling a fixed collection. [Profile.insert](TreeThree/Insertion.lean) tests whether a new object can be included after rearranging the old ones.
- [ProfileTrees.reduction](TreeThree/ProfileTrees.lean) reduces convex tree games to families closed under taking allowed embedded trees. The test uses adjacent sizes. [ProfileTrees.transition](TreeThree/Transition.lean) shows that either all eligible extensions are present or one newly available witness determines all omissions.
- [Sorted](TreeThree/Sorted.lean) and [SortedPairs](TreeThree/SortedPairs.lean) give exact endpoints for sorted pairs, both with and without a row restriction.

### Drafts and leads for resumption

- [ProfileResearch.md](ProfileResearch.md) explores further consequences and obstructions. [BranchSplit.md](BranchSplit.md) gives a proposed counterexample to an exchange with a fixed prefix. The unrestricted exchange remains open.
- [SortedPair.md](SortedPair.md) and [SortedPairGap.md](SortedPairGap.md) describe two arguments for the game on a stem and two sorted arms. The triple case awaits review and formalization. The result would concern a restricted game.
- For the binary stage, investigate whether an optimum must first intersect the class of ladders with at most one fork per side subtree before entering the single-fork stage. For the lower bound, investigate several green branches bearing blue markers at the same depth as a way to repeat the two-level construction. Both are ideas only.
- At this point the new modules still needed to be included in the aggregate audit.

## Verified checkpoint 10 · marker budgets and the all-green tail

- [Surplus.comparison](TreeThree/Surplus.lean) improves the bound at checkpoint 8. The depth-two stage starts with nine short markers on the first pass. The depth-one stage uses the available space for two additional long branches. A full one-colour history can follow. See the [note](paper/markers.pdf) and [proof guide](Goucher.md).
- The [verification transcript](verification.txt) now includes the checkpoint 9 results, the full reduction and the stronger marker bound. [Check.lean](Check.lean) requests 109 distinct axiom reports and runs 12 small checks. The driver rejects duplicate requests and also runs [the opening enumeration](check_opening.py).
- [Googology PR #42](https://github.com/yhay81/googology/pull/42) targets the fivefold benchmark alone, using that project's own definitions and Lean 4.36.0. It is separate from the stronger inequalities here. The local checker accepted that comparison. See the pull request for the live status.
- Independent review is pending. The stronger lower bound does not determine the optimum.

## Verified checkpoint 11 · repeated diagonal iteration (local draft)

- [Spine.comparison](TreeThree/SpineBound.lean) proves that one diagonal step beats the full checkpoint 10 expression and the formula from [Deedlit, 2013](https://math.stackexchange.com/a/320162). [The construction](Spines.md) then iterates this step, starting with $N+1$ long arms and ending at zero. See [the illustrated proof](paper/spines.pdf).
- The [new files](tools/counts.txt) add 874 Lean source lines and 59 explicitly declared theorems or lemmas. A fresh project build with the pinned dependencies passed 130 distinct axiom checks and 12 small Lean tests. [Independent finite checks](check_spine.py) examined 97,344 ordered pairs and 7,488 fork exclusions. The [transcript](verification.txt) includes the precise result.
- Codex agents generated this work. No independent human verification, journal acceptance, overall priority or exact evaluation is claimed. The original release remains a snapshot of the earlier result.

## Verified checkpoint 12 · size of the improvement (local draft)

- The earlier checkpoint gives the score. [SpineGap](TreeThree/SpineGap.lean) measures how much it exceeds the larger earlier benchmark $B$. Both $B\cdot 2^B$ and $T^{[B]}(B)$ are strictly smaller than the checkpoint 11 guarantee, where $T(n)$ is a tower of $n$ twos. The score itself is unchanged.
- The [revised paper](paper/spines.pdf) leads with the comparison, explains iteration with a toy example, and includes two diagrams and the verification details. The [full run](verification.txt) passed 137 distinct axiom checks and 12 small Lean tests. No public release or journal submission has been made for either local checkpoint.

## Verified checkpoint 13 · grouped counters

- [Segment.comparison](TreeThree/SegmentBound.lean) strictly exceeds checkpoint 11, including its entire final one-colour game. A blue arm with a green child marks the boundary between two groups. An embedding cannot decrease the number of boundaries.
- The first section of [Ranks.md](Ranks.md) gives the exact formula and timing convention.

## Verified checkpoint 14 · arbitrary finite ranks

- [Band.engine](TreeThree/BandRank.lean) proves the rule at every finite rank. The rank of a row is its number of long blue arms. At equal counts of the top rank, an embedding of the leading row forces a comparison of the short counters.
- [Band.distance](TreeThree/BandBound.lean) proves a strict increase even after iterating towers of twos from the checkpoint 13 score once per guaranteed move.

## Verified checkpoint 15 · two remaining countdowns

- [BandTail.reserved](TreeThree/BandTail.lean) retains the lengths from two distinct ranks. A single further row and then a countdown with no rows turn that extra space into a longer play. [BandTail.distance](TreeThree/BandTail.lean) proves the repeated-tower comparison a second time, now starting at the full checkpoint 14 score.

## Verified checkpoint 16 · joint budgets and the remaining interval

- [Joint.comparison](TreeThree/JointHorizon.lean) proves a new ceiling at most as large as the old one. [Joint.strict](TreeThree/JointBound.lean) proves strictness for a small product code. Strictness for TREE(3) itself remains open.
- [Bracket.admissible and bounds](TreeThree/Bracket.lean) convert the lower bound, both early floors and the refined ceiling into an interval for the input to the known exact endgame. [Joint.md](Joint.md) explains the proof and its limitations.
- A fresh build from the staged sources using the pinned dependency cache produced the same [transcript](verification.txt) as the working checkout. It passed 204 distinct axiom checks, 12 Lean smoke tests, the opening counts and both tree-pair tests. The 15 new lower-bound modules have 1,881 lines and 140 explicit theorem or lemma declarations. These checkpoints are local, with no claim of priority or external review.

## Verified checkpoint 17 · two openings suffice

- [OpeningHC](TreeThree/OpeningHC.lean), [OpeningFive](TreeThree/OpeningFive.lean) and [OpeningTwo](TreeThree/OpeningTwo.lean) narrow the list from 18 to 10 to five to two. At least one of D and E attains the optimum simultaneously for all five games. This does not exclude a tie or additional optimal openings.
- [OpeningAD.transfer](TreeThree/OpeningAD.lean) obtains 23 preliminary moves and three copies per term. [OpeningTwo.gaps](TreeThree/OpeningTwo.lean) also proves nine extra moves over F and G in the colour game.
- The remaining comparison might select one opening. Evaluating the winning continuation is a separate problem.

## Verified checkpoint 18 · fourteen cases after E

- [OpeningRename.listed](TreeThree/OpeningRename.lean) renumbers a tree with its root first while preserving embeddings in both directions. [OpeningTable](TreeThree/OpeningTable.lean) uses proposed maps to speed up enumeration. The kernel checks each witness and the entire table. An earlier exhaustive run checked the same coverage by directly searching every injection.
- [OpeningFour.cover and split](TreeThree/OpeningFour.lean) prove that all legal fourth moves after E, including smaller ones, are covered by the 14 cases of [WCompare](WCompare.md). Proving the 14 inequalities against D would select D as an optimal opening. Checkpoint 21 completes the second step.

## Verified checkpoint 19 · use the opening in the ceiling

- [OpeningCeiling.oldLength and discarded](TreeThree/OpeningCeiling.lean) identify 27 entries including repeats at the start of the two-colour upper calculation and exhibit an entry that can be omitted. OpeningCeiling.restricted proves two entries suffice. OpeningCeiling.bounds compares both the raw and the projected ceilings. See [the formulas](Joint.md#use-an-optimal-opening-before-taking-the-upper-bound). No strict inequality for the full game is claimed.
- A fresh build using the pinned dependency cache matched the working checkout byte for byte in the [verification transcript](verification.txt). The run passed 240 distinct axiom checks, 12 Lean smoke tests and the three original Python checks. The extension now has [19,288 source lines](tools/counts.txt), including comments and whitespace. This count excludes the imported Barstein sources.

## Verified checkpoint 20 · counting two finite regions

- [Capacity.rectangleJump](TreeThree/CapacityBox.lean) exactly solves the finite part of a restricted continuation. [Capacity.certified](TreeThree/CapacityJump.lean) checks a 196-digit displacement of its budget. [Capacity.concrete](TreeThree/CapacityPrefix.lean) reaches a prefix in D where that continuation is legal. Other moves may also remain legal. See [the scope of the proof](ResearchAutomata.md#what-lean-has-certified).

## Verified checkpoint 21 · D is optimal

- [ESix.discard](TreeThree/ESix.lean) settles eight fourth moves after E. [EThree.discard](TreeThree/EThree.lean) settles J₁, J₂ and L₂. The remaining K₁, K₂ and L₁ use 61 copies per original move after 361 preliminary moves from D.
- [OpeningOne.gap](TreeThree/OpeningOne.lean) proves the D continuation in the colour game is at least three times the E continuation plus six moves. [OpeningOne.joint](TreeThree/OpeningOne.lean) selects D for all five objectives. See the [guide](Single.md) for the distinctions between this proof and the drafts. Optimality of D is an existence result for the full game.

## Verified checkpoint 22 · retaining successful comparisons

- [Trim.simulation](TreeThree/TrimBound.lean) proves the updated upper bound never exceeds the previous recursion. [Trim.sharp](TreeThree/TrimExact.lean) proves exactness on finite sums and products built from unit and empty. The [old excess](TreeThree/TrimGap.lean) on a two-row grid of width $k$ is exactly $\binom{k}{2}$.
- [SingleCeiling.packedFork](TreeThree/SingleCeiling.lean) and [OpeningOne.bounds](TreeThree/OpeningOne.lean) reduce the two-colour branch to the fork alone. The new raw and projected ceilings are no larger. Strict change at the actual input is open.

## Verified checkpoint 23 · repeated descents through the ranks

- [AfterBand.distance](TreeThree/AfterBand.lean) proves the new construction exceeds a repeated tower calculation starting from the full checkpoint 15 guarantee. [Window.bounds](TreeThree/Window.lean) integrates it with the earlier floor and the single-opening ceiling. [Formulas](Ranks.md#repeating-a-full-descent-through-the-ranks) explain the parameter choices.
- A fresh build from the staged sources matched the working checkout byte for byte in the [transcript](verification.txt). Both passed 308 distinct axiom checks, 12 Lean smoke tests and the three original Python checks. The extension had 26,708 physical Lean lines at this checkpoint, excluding the imported Barstein sources.

## Verified checkpoint 24 · the fourth move after D

- [Fourth](TreeThree/Fourth.lean) unifies the two coverage arguments. The kernel checks the D and E hints against their respective full lists. [DFour](TreeThree/DFour.lean) covers 15 D rows, and [DFourStrict](TreeThree/DFourStrict.lean) verifies pairwise incomparability and strict loss from any smaller fourth move in the colour game.
- [DFour.joint](TreeThree/DFourLift.lean) proves the existence of a common fourth move for all five objectives. The [15-to-two reduction](AfterD.md) has finite evidence only. The [skeleton](DSkeleton.md) and [adjacent-size comparison](Payload.md) are paper arguments with tests, including counterexamples to direct shortcuts.

## Verified checkpoint 25 · independent counters on guard branches

- [Guard.wavePlay](TreeThree/GuardWave.lean) permits independent restarts by decreasing height differences among additional branches. [Guard.distance](TreeThree/Guard.lean) strictly improves the complete checkpoint 23 guarantee, including its tail. [GuardWindow.bounds](TreeThree/GuardWindow.lean) retains all earlier interval constraints. The exact input and literature priority remain unknown.
- A fresh build of the staged sources and the working checkout gave identical [transcripts](verification.txt). Both passed 337 distinct axiom checks and 12 Lean smoke tests, plus the three original Python checks. The [extension](tools/counts.txt) now has 28,140 Lean source lines across 222 files, excluding the upstream source. The six exploratory programs run separately.

## Verified checkpoint 26 · two candidates for turn four

- [DPrelude.ready](TreeThree/DPrelude.lean) supplies turns 5 through 130. [DTransfer](TreeThree/DTransfer.lean) combines that play with the [short](TreeThree/DShort.lean), [sibling](TreeThree/DSib.lean) and [binary](TreeThree/DBin.lean) codes. [DTwo.gap](TreeThree/DTwo.lean) eliminates thirteen candidates. The 22-fold comparison applies to restricted continuations.
- [DTwo.tree](TreeThree/DTwo.lean) expresses the full maximum via the fork with a stem or the path. Their relative lengths are unknown. [The new draft](Layered.md) explores later moves, including a failed exchange.

## Verified checkpoint 27 · every optimum has the same first three moves

- [Blocks.all](TreeThree/Blocks.lean) strengthens the imported endpoint argument for all alphabets of size at least three. A strict replay rules out an early change. Preserving the first pure tree through an exchange forces its original turn to equal the separated endpoint.
- [DUnique](TreeThree/DUnique.lean) treats smaller representatives and all original pairs. [Forced.three](TreeThree/Forced.lean) puts both results together. See [the drawings](Forced.md). Further phase and tuple claims in [Decomposition](Decomposition.md) remain on paper, with [small tuple experiments](tools/tuple_words.py).

## Verified checkpoint 28 · variable fan widths and turn-five upper bound

- [FanGuard.distance](TreeThree/FanGuard.lean) strictly beats the full checkpoint 25 construction even after applying the tower of twos to that bound as many times as its value. [FanGuard](FanGuard.md) gives the formulas. [FanWindow.bounds](TreeThree/FanWindow.lean) retains the existing interval constraints.
- [PayloadBound.bounds](TreeThree/PayloadBound.lean) intersects the preceding ceiling with a common expression at turn 5. [PayloadCode](TreeThree/PayloadCode.lean) reflects comparisons from the simplified language. It need not preserve all real comparisons. Strict numerical improvement of the upper endpoint remains open.
- Fresh and working builds produced byte-identical [transcripts](verification.txt) with 400 distinct axiom checks, 12 Lean smoke tests and three Python regressions. The [measurement](tools/counts.txt) records 32,601 extension lines in 262 files. The 56 dedicated lower-bound files contain 6,389 lines. This checkpoint is local and unreviewed.

## Verified checkpoint 29 · all phase boundaries and final shapes

- [Phase.all and assemble](TreeThree/PhaseAll.lean) and [Phase.combIff](TreeThree/PhaseComb.lean) prove both the separation and free combination of optimal blocks. [Phase.last](TreeThree/PhasePaths.lean) proves the terminal path countdown for every longest history on at least three colours.
- [The final trees](Phases.md#which-trees-finish-the-blocks) of the blue, nonbinary, binary noncomb and one-fork blocks have sizes 1, 4, 5 and 3 in the three-colour game. [The final nonpath](TreeThree/LastCherry.lean) is always followed by exactly $(N+1)/2$ paths, for an optimum of length $N$.
- [MustPlay.three](TreeThree/MustPlay.lean) uses [insertion](TreeThree/Insertion.lean) to show that all 15 four-vertex choices in the colour game occur by turn $W-1$. Determining the order of the two possible fourth moves is still open.

## Verified checkpoint 30 · two ways through turn five

- [T5](T5.md) gives a common continuation of 8,589,934,589 terms followed by any allowed Safe game. [T5Short.strict](TreeThree/T5Short.lean) rules out one specific fifth choice after either fourth move, with a loss of at least four turns in the colour game.
- [T5Wide](TreeThree/T5Wide.lean) leaves a free branch after only ten preliminary trees. The [proposal for two independent branches](T5Ideas.md) still lacks a general proof.

## Verified checkpoint 31 · three larger lower bounds

- [HighFan](HighFan.md) resets the fan construction with an extra outer branch. The old opening fails and the repaired split uses an extra blue leaf.
- [SafeBound](Safe.md) uses 19 extra vertices to expand a Safe sequence, then applies that result 452,101,820 times from the later starting turn. [SafeBoost](SafeBoost.md) uses three Low blocks and a one-colour ending within the free branch. It buys at least $2^P$ expansions where $P$ is the entire HighFan guarantee. The replay sequence by itself strictly beats SafeBound including its ending.
- The comparison concerns these symbolic guarantees. It gives neither an evaluation of the one-colour maximum at these inputs nor a claim of priority.

## Verified checkpoint 32 · quantitative restrictions on the earlier turns

- [LowFork.step](TreeThree/LowFork.lean) and [Ternary.step](TreeThree/Ternary.lean) convert extra allowance into complete phase replays. [PhaseBounds](PhaseBounds.md) propagates the latest floor forward and the turn-5 ceiling backward. The earlier phases receive strictly smaller caps than the inherited ceiling for the start of the combs. The projected ceiling for TREE(3) is unchanged.
- Working and isolated builds produced byte-identical [transcripts](verification.txt) with 504 distinct axiom checks, 12 Lean smoke tests and three Python regressions. The [measurements](tools/counts.txt) report 37,447 lines of project Lean in 305 files, with 9,101 lines in 82 dedicated lower-bound files. The proofs are local, with no independent human review.

## Verified checkpoint 33 · exact counts of endings

- The two-coordinate argument from checkpoint 32 is now formalized. Equality in the [strip estimate](TreeThree/TwoCoordCut.lean) forces each new minimum to decrease by exactly one. A descending row or column must be exhausted before the next decrease. [Binary words](TreeThree/TwoCoordCount.lean) give a bijection with all optimal pair histories.
- [TwoCoord.suffixCount](TreeThree/TwoCoordSuffix.lean) counts exactly $(N+1)/8$ shape histories starting at turn $z$, where $N+1=2^z$ and the last colour is fixed. The earlier blocks may be held fixed. [The sizes](TreeThree/TwoCoordSizes.lean) are independent of the word, and [twoEndings](TreeThree/TwoCoordWindow.lean) gives exactly two histories for each suffix length from $(N+1)/2+2$ to $3(N+1)/4$ inclusive. See [the proof guide](TwoCoordinates.md). The analogous higher-dimensional argument is still open.

## Verified checkpoint 34 · the next forced move and its consequences

- [Fifth.choice](TreeThree/Fifth.lean) handles both residual games. The fifth move is a five-vertex path after F and a blue vertex above a green three-leaf star after L. [Fifth.three](TreeThree/FifthFull.lean) applies the statement to every longest original game. [FifthClocks](TreeThree/FifthClocks.lean) propagates the decision and any tie through every earlier endpoint.
- A layered code into the common Safe game excludes early Safe choices. [The initial bound](TreeThree/LadderSmall.lean) pays for 950,000,000 copies per source term. [The general estimate](TreeThree/LadderDelay.lean) varies both marker width and recursion depth. If $M$ is the Safe maximum at turn 10, every tree on turns 5 through the tower of $M+6$ twos must contain the other fourth pattern. [Fifth.delayThree](TreeThree/FifthDelay.lean) gives the literal chronology and the required late appearances. See [the drawings and estimates](Fifth.md).

## Verified checkpoint 35 · diagonal replay and strict lower endpoint

- [BoostNext.cheap](TreeThree/BoostNextCheap.lean) lowers the unrestricted replay cost from 19 vertices to 16. For higher levels the cost is quadratic in the level. [The diagonal construction](BoostNext.md) can increase its level after each move on a branch. [BoostNext.growth](TreeThree/BoostNext.lean) places the entire SafeBoost bound $P$ in all three positions of the benchmark $J_P^{[P]}(P)$ and strictly beats that benchmark.
- [BoostWindow](TreeThree/BoostWindow.lean) bounds the older independent lower tests to show strict increases in the floors for $W,v,u$ and in the projected score. This last comparison does not follow from increasing just one of the inputs to a maximum.

## Verified checkpoint 36 · four terminal labels and an upper-bound strategy

- [FourLabels.bounded](TreeThree/FourLabels.lean) shows that each blue payload has at most three green vertices after the forced fifth move. The new upper calculation represents each possibility with a distinct terminal label. [FourLabels.bounds](TreeThree/FourInterval.lean) intersects this turn-six estimate with the previous ceiling. No strict reduction of the upper endpoint has been proved.
- [An extra turn](ExtraCap.md) can be reserved inside several specific residual calculations, including [interleaving of terminal roots with singleton bags](TreeThree/ExtraCapSum.lean). The proof does not yet transport that gain through every initial grammar.
- The working and isolated runs produced identical [verification transcripts](verification.txt) and [measurements](tools/counts.txt). The 616 distinct axiom checks, 12 Lean smoke tests and three Python regressions passed. The extension has 42,611 Lean lines in 342 files. Of these, 92 dedicated lower-bound files have 10,043 lines. The [index](RESEARCH.md) now records 69 routes. At this checkpoint the work was private and awaiting independent review.

## Verified checkpoint 37 · the forced sixth move

- [Shortening the large tag](TreeThree/SixThin.lean) treats both branched sixth moves at once. Each costs at least eight moves within the restricted block. [SixClass.three](TreeThree/SixClassHistory.lean) forces a green double stem over the unplayed four-vertex pattern in every optimum. [The sixth-move guide](SixClass.md) gives both histories.
- [Prefix.iff](TreeThree/SixClassPrefix.lean) identifies the same winning prefixes at all five endpoints for any legal blue-containing prefix beginning with an all-blue tree. It makes no claim about the ranking of losing prefixes.

## Verified checkpoint 38 · two histories through turn seven

- [SevenReplay](TreeThree/SevenReplay.lean) rules out a single two-vertex side by at least seven restricted moves, leaving the three unordered pairs of leaf colours. The comparison even works for a green root over a blue leaf, which cannot itself enter the blue-rooted tag.
- [LeafReplay](TreeThree/LeafReplay.lean) allows arbitrary interleaving of terms containing the tag with terms avoiding it. The mixed-leaf case moves the one possible double tag forward and adds three blue leaves to each unmarked term. The green-green case uses one additional blue leaf and treats a second tag as a distinguished side. The proposed general sorting lemmas remain open and were unnecessary.
- [Seventh.margin](TreeThree/Seventh.lean) gives losses of at least five and two moves respectively in the blue-containing game for each fourth choice. [The two openings](Seven.md) have the same ordering and ties in the restricted and full games. Turn seven has two blue leaves in every optimum. Either unrestricted residual from turn eight could still be larger.

## Verified checkpoint 39 · iterating the diagonal

- [DiagonalNext.growth](TreeThree/DiagonalNext.lean) uses a second diagonal with overhead 69. The previous full direct guarantee fits as level, iteration count and input in the comparison. The [third diagonal](DiagonalNext.md#possible-third-diagonal-unproved) is still a proposal.
- [ScoreGrowth.lower](TreeThree/ScoreGrowth.lean) compares projected endpoints. Repeatedly applying the tower function to the previous projected floor, with iteration count equal to that entire floor, falls strictly short of the new one.

## Verified checkpoint 40 · a strict gain at both ends

- [ExtraCap.pureRoom](TreeThree/ExtraCapGain.lean) transports the extra turn through all four upper estimates. [Increasing the nonbinary start by one](TreeThree/ExtraCapGainRoot.lean) buys at least eight turns at the next phase. [Repeated binary blocks](TreeThree/ExtraCapGainPair.lean) convert these into a reduction of $c_7$ before the endgame, as defined in [ExtraCap](ExtraCap.md).
- [Narrow.windows and bounds](TreeThree/Narrow.lean) show strictly tighter lower and upper endpoints for $W,v,u$ and TREE(3). [Interval](Interval.md) defines the exact old and new expressions. The verified comparisons are internal to this project. No independent priority claim is made.

## Verified checkpoint 41 · isolating the difference between the last two orders

- [Spare.opposite](TreeThree/Spare.lean) verifies opposite comparisons for two possible eight-vertex sources and the nine-vertex double tag. [Spare.criterion and paid](Seven.md#why-exchanging-the-two-patterns-fails) remove the difference for arbitrary pure side forests at a cost of three extra source vertices. This leaves the timing and the other classes of trees unresolved.
- The extension has 50,042 physical Lean lines in 394 files. The 99 dedicated modules for the direct lower bound have 10,949 lines. See the [scope of measurement](tools/counts.txt). The [index](RESEARCH.md) now records 81 routes. At this checkpoint the work was private and awaiting independent review.
- The working checkout and an isolated source build produced identical [proof transcripts](verification.txt) and [measurements](tools/counts.txt). Both passed 793 axiom checks, 12 Lean smoke tests and three regression programs. Seven additional exploratory programs passed separately.

## Verified checkpoint 42 · one extra vertex per move

- After the two seventh moves, [ShiftReplay.paid](TreeThree/ShiftReplay.lean) handles arbitrary interleavings with three extra vertices. [ShiftOne.extend](TreeThree/ShiftOne.lean) brings that cost down to one extra vertex on every turn, with four more moves at the end, for the blue-containing game.
- [ShiftPhase.phase](TreeThree/ShiftPhase.lean) factors both continuations at any starting allowance of at least four. [ShiftBounds](TreeThree/ShiftBounds.lean) transfers the shift to the full game. With allowance nine, either continuation exceeds a tower operation applied to TREE(3) as many times as TREE(3) itself. The actual game starts these continuations with eight vertices.
- **Finite check.** A fixed substitution even on just one or two moves fails at eight. [The counts](OpeningShift.md#a-fixed-substitution-cannot-do-this-at-the-real-allowance) rule out both directions despite equal pools. This remains a Python calculation. The exact comparison is open.

## Verified checkpoint 43 · spend every four extra turns on an endgame

- [CapPeel](TreeThree/CapPeel.lean) and [CapIter](TreeThree/CapIter.lean) replace the fixed subtraction by repeated inversions. The older eight-turn increase already pays for two. [CapWindow](TreeThree/CapWindow.lean) proves the comparison for any verified number of repetitions of at least two.
- [Four](TreeThree/HighInsert.lean), [five](TreeThree/HighTriple.lean) and [seven](TreeThree/HighExtra.lean) preliminary trees increase the available binary allowance to five, six and eight. At eight the [exact gain calculation](TreeThree/CapHeight.lean) permits one inversion for each unit of a tower of 65,538 twos.
- The [interval at this checkpoint](Inversion.md) combines [CapFinal.interval](TreeThree/CapFinal.lean) with checkpoint 39. It tightens the upper endpoint again with the same lower endpoint as checkpoint 40. No equal-budget winner, exact value or literature priority is established.
- The audit driver now recognizes Lean's explicit report of an empty axiom set as well as the standard allowlist. It rejects missing and duplicate reports. The arithmetic lemma for a tower of four twos uses no axioms.
- Both the working checkout and the isolated build passed 888 axiom checks and 12 Lean smoke tests. Their [verification transcripts](verification.txt) and [measurements](tools/counts.txt) agree byte for byte. The extension now contains 52,820 physical Lean lines in 418 files, including 3,693 explicit theorem and lemma statements by the line-based count. All three regression programs and the eight exploratory programs passed. The research index covers 90 routes.

## Verified checkpoint 44 · variable-depth replays

- [Hyper.outer and Hyper.store](TreeThree/HyperTag.lean) keep earlier exclusions valid while replacing the marker at an inner level. This proves a form of the proposed third diagonal, with a 131-vertex charge instead of the conjectured 97. The cheaper version still requires a different proof.
- A fixed multiplier of 65,536 handles the allowance up to depth 144, where the charge is 64,991. The [variable estimate](TreeThree/HyperCost.lean) only needs to hold at arguments at least the seed $n$. This allows a multiplier of $2^n$ and [every depth up to $n$](TreeThree/HyperPlay.lean).
- [HyperBound.comparison](TreeThree/HyperBound.lean) verifies three strict improvements in the direct count, through levels 3, 144 and the full seed. Each count exceeds the preceding direct bound with its one-colour ending. The [guide](Hyper.md) gives the formulas and maps the symbols to Lean.

## Verified checkpoint 45 · a four-level comparison with the preceding full score

- [HyperWindow](TreeThree/HyperWindow.lean) raises all three phase floors. The [previous score](TreeThree/HyperBridge.lean) can itself serve as the repetition count for full diagonal jumps. Six extra units of the ternary allowance pay for [another level of repetition](TreeThree/HyperCycles.lean).
- The [numerical spread](TreeThree/HyperSpread.lean) is strong enough to repeat the previous step twice more in the comparison. [HyperFinal.interval](TreeThree/HyperFinal.lean) proves $R_4(L)<L_{\rm new}\le\mathrm{TREE}(3)\le U_2$ for the previous projected lower bound $L$ and the ceiling from checkpoint 43. The exact value, the winner on turn four and priority remain open.
- A direct conversion of two very large expressions hit Lean's recursion limit. Keeping the repetition count as a parameter until the last application avoids expanding it. All [996 axiom checks](verification.txt), 12 Lean smoke tests and three Python regression programs passed in both the working and isolated builds. Their transcripts and [measurements](tools/counts.txt) match byte for byte. There are 54,199 lines in the 430 extension files, with 11,843 lines in 107 dedicated lower-bound files. The index now covers 94 routes.

## Verified checkpoint 46 · the eighth tree is forced within each row

- [EightTime](TreeThree/EightTime.lean) and [EightReplay](TreeThree/EightReplay.lean) exclude an early unmarked move, a seven-vertex swap and a single-side continuation. The single-side replacement gains six moves. [Eight.eighth](TreeThree/Eighth.lean) leaves six distinct legal choices in each row.
- The [three-green-leaf replay](TreeThree/EightGreen.lean) and [path replay](TreeThree/EightChain.lean) gain at least one move. [Three other shapes](TreeThree/EightFour.lean) lose at least four. These counts are for the blue block, with the fourth choice fixed.
- [EightFinal.three and realized](TreeThree/EightFinal.lean) force the unused pattern with one blue and two green leaves under a green root. The [opening guide](Eight.md) records the two histories, their remaining maxima and the comparison proofs.

## Verified checkpoint 47 · better separation and the next budget

- [PureJump.jump](TreeThree/PureJump.lean) shows that one extra vertex at a one-colour start of at least $2^{999}$ beats a tower of 65,538 twos worth of iterations of the diagonal rule applied to the earlier total length. [EightLoss.margin and separation](TreeThree/EightLoss.lean) transfer the gain to the unrestricted games after the six alternatives. The two surviving histories tie or have at least this separation.
- [NineTime.three](TreeThree/NineTime.lean) forces nine vertices and the unused four-vertex pattern. A larger legal extension could otherwise be inserted before the proposed ninth move. The ninth shape is open.
- **Finite tests.** [Ninth-move enumeration](tools/ninth.py) leaves 32 marked shapes of size nine per row. [Rescheduling after swapping tags](tools/complex_ninth.py) fails on two small sets. [A proposed replay](tools/ninth_replay.py) passes 915,116 and 915,112 ordered pair checks in the two rows across 24 candidate exclusions each. None of these 24 is eliminated by that test alone.

## Verified checkpoint 48 · an entire green game before the side game

- [WidePure.wide](TreeThree/WidePure.lean) inserts $w(8)$ moves at turn 15 in a green side branch beside the unused tag and a green leaf. The ten earlier trees still work. The shift increases both the side game and the following blue allowance.
- [PureBudget.paid](TreeThree/PureBudget.lean) places the checkpoint 45 projected lower endpoint $L$ within the first extra replay. [PureGrowth](TreeThree/PureGrowth.lean) and [PureLevels.reach](TreeThree/PureLevels.lean) show that three more applications of the depth-$d$ rule pay for level $4+d$ of repeated tower operations.
- [PureFinal.fixed and interval](TreeThree/PureFinal.lean) prove $L+R_{4+2^{999}}(L)<L'\le\mathrm{TREE}(3)\le U$. The [full comparison](Pure.md) uses the larger seed itself in the level index. The upper endpoint is unchanged. No priority claim is made.
- The two builds passed [1,254 axiom checks](verification.txt), 12 Lean guards and all three Python regressions. The verification transcripts and [measurement reports](tools/counts.txt) matched byte for byte. The extension contains 59,104 physical lines in 471 files, including 12,453 lines in 112 dedicated lower-bound files. All eleven exploratory programs passed. The [index](RESEARCH.md) now records 110 routes.

## Verified checkpoint 49 · the ninth move

- [Nine.gap](TreeThree/NineGap.lean) proves a uniform loss of at least two blue-containing moves for any full marked choice other than $G(z,z)$. [Nine.three](TreeThree/Ninth.lean) carries this to every longest play. The [diagram](paper/nine.svg) displays both rows.
- The finite ten-tree replay at O41 remains a separate experiment. A twelve-tree replacement proves the first 24 exclusions with an eleven-turn gain. A ten-tree replacement handles five more, and two three-tree replacements handle the last two losses. [Nine.md](Nine.md) explains the proofs. [Independent counts](tools/ninth.py) give $17+7+5+1+1+1$ in each row.

## Verified checkpoint 50 · both fourth choices win

- The ninth tree excludes a second copy of the unused pattern as a side. [Marked plays](TreeThree/TwinRows.lean) translate at equal cost after turn nine. The unmarked game is common to both rows.
- At allowance $j\ge10$ a late marked tree of size at least $j$ can supply $j-3$ preliminary trees followed by five more. Using the first unmarked tree as the new marker permits a [replay](TreeThree/TwinExchange.lean) of the rest at a cost of at most $j+1$ per tree. Thus every optimum separates.
- [Twin.equal, realized, transport and formula](TreeThree/TwinFinal.lean) settle the tie at all five endpoints. Any optimal marked block from either row can precede the same optimal unmarked blue-containing suffix. The marked, unmarked and pure maxima still require evaluation.

## Verified checkpoint 51 · a smaller upper bound

- The [terminal encoding](TreeThree/UpperGhostRaw.lean) permits a spare expression before every encoded continuation after only seven moves. [UpperGhost.middle](TreeThree/UpperGhostRoom.lean) uses it to bound the entire game by the old ceiling for the binary start minus six.
- [UpperGhost.roundedJump](TreeThree/UpperGhost.lean) beats the previous upper bound even after $\lfloor M/8\rfloor$ diagonal tower operations, with $M$ the old binary-start ceiling. [Twin.interval](TreeThree/TwinInterval.lean) combines this with the checkpoint 48 lower result. [Ceiling.md](Ceiling.md) describes the two inversions. Priority and independent review remain open.

## Checks for checkpoints 49 to 51

The working tree and a separate build with freshly compiled project and upstream sources produced identical verification transcripts and measurement reports. Both used the pinned Lean 4.19.0 toolchain and the same cached package dependencies. All 1,370 axiom checks, 12 guards and three regression programs passed. The extension now has 63,777 lines in 512 files. The research checks passed for 122 entries, 12 finite programs and both generated opening diagrams.

## Turn ten · finite test

[The marked pools](tools/tenth.py) have 140 shapes in each row. The test verifies all 19,600 ordered comparisons per direction and direct counterexamples to exchanging the tags across an interleaved pair. Every smaller shape has an affordable proper enlargement. The remaining 88 full-size possibilities have one through five sides. These counts are separate from the unbounded Lean theorems.

## Verified checkpoint 52 · a longer play

[WidthBoost.equality](TreeThree/WidthBoostBridge.lean) proves that projecting the previous count to a possible endgame score left the guarantee unchanged. The new gain comes from [playing that whole guarantee inside a marked block](TreeThree/WidthBoostRoll.lean) and repeatedly using two more side games at a time. Decreasing the length of a fixed path separates consecutive stages. When only one fixed path remains, the free side needs extra green parents as well. [The cost proof](TreeThree/WidthBoostMath.lean) lets the replay depth change between pairs.

## Verified checkpoint 53 · many upper inversions

[Two expression coordinates](TreeThree/UpperShiftRoom.lean) allow a sequence of extra moves before the real play in all four upper calculations. [Fourteen stages](TreeThree/UpperShiftGap.lean) cover the old lower endpoint. [Repeated.comparison](TreeThree/Repeated.lean) proves the new upper estimate remains below the previous one even after $4L+19$ diagonal tower operations, with $L$ the checkpoint 48 lower bound. The lower comparison repeats $x\mapsto x+R_{4+x}(x)$ more times than a tower of 65,538 twos. The [guide](Repeated.md) separates the stronger symbolic interval from its arithmetic corollary.

## Verified checkpoint 54 · the tenth tree and the two copies of the continuation

- [MarkedNext.phases](TreeThree/MarkedNextWide.lean) orders every optimal marked block by the number of sides beside the tag. The three parts have at least three, exactly two, and at most one. The simple part ends in [two fixed moves](TreeThree/SimplePhaseOptimal.lean).
- [TenOpening.optimal](TreeThree/TenFinal.lean) forces the tenth tree in the original game. It has a green root, one copy of the pattern passed over on turn four, and five green leaves. [The exclusions](Ten.md) replace each losing first forest with a longer legal history.
- [GreenForests.residual and formula](TreeThree/TenFinal.lean) reduce the next part to a forest game with widths three and four and total allowance six. The same continuation appears twice. The remaining maxima are unknown.

## Checks for checkpoints 52 to 54

The working tree and a separate build with freshly compiled project and upstream sources gave identical verification transcripts and measurement reports using Lean 4.19.0 and the same cached dependencies. All 1,503 axiom checks, 12 guards and three regression programs passed. [The measurement report](tools/counts.txt) records 68,814 physical lines in 554 extension files. The [research checks](tools/check_research.py) cover 137 entries, 12 finite programs and three opening diagrams. The [finite test](tools/tenth.py) finds seven triples and three quadruples at full cost six for the next forest. None has been shown optimal at that turn.

## Verified checkpoint 55 · one varying side

- [Eleven.optimal](TreeThree/ElevenFinal.lean) fixes turn eleven in both rows. A [first triple](TreeThree/ElevenFirst.lean) would come too soon. Every wrong quadruple would leave [at most 23](TreeThree/ElevenQuad.lean) more consecutive quadruples.
- [Two distinct replay arguments](Eleven.md#why-the-opening-is-forced) give the delay and the separation. The first has too much overhead to handle late interleaving. The second uses a shortest arm, seven extra triples and prunings of the late large move.
- [The forest identity](TreeThree/ElevenLength.lean) splits the two opening moves, one free tree and a game of triples. From turn twelve at least 844,424,930,131,960 consecutive frames in every longest play have just one varying side. [GreenStem.giroux](TreeThree/GreenStem.lean) formalizes the existing numerical lower bound. The overall interval in checkpoint 54 is unchanged.
- Two builds with shared dependency caches returned identical verification and measurement reports. All 1,541 axiom checks and three regression programs passed. The 21 new Lean files contain 2,255 lines. The research checks cover 142 entries, 12 finite programs and four opening diagrams.

## Verified checkpoint 56 · the three-leaf star on turn twelve

- [StarFirst.project](TreeThree/StarFirst.lean) sends the continuation of every other first shape to partitions with initial allowance four. [Young.bound](TreeThree/Young.lean) covers arbitrary orders and undersized moves by at most fifteen decreasing groups after the first partition.
- [Twelve.weakFirst and optimal](TreeThree/Twelve.lean) give the 196,604 ceiling for nonstar starts and force both rows through turn twelve. The formal proof uses the one-colour lower bound from checkpoint 55. There is no assumption about the proposed upper bound after the star.
- Verification and measurement agree between two builds. The transcript records 1,561 axiom checks. The total extension now comprises 584 Lean files and 72,056 lines. The research suite checks 146 entries, 13 finite programs and five diagrams.

## Earlier draft · binary trees after the star, resolved by checkpoint 57

- [WeakOpening.md](WeakOpening.md) proposes a matching upper bound for lowercase tree(3). The argument reflects unaffordable pairs when the first path is played. Small recurrences suffice for the needed stem budgets, so it avoids assuming the full sorted-triple formula. The new case analysis and the general interleaving arguments still need verification.
- [Finite checks](tools/weak_openings.py) confirm the tables, eight structural tests on binary trees up to 17 vertices, and three long-play prefixes with matching residuals through size 15. The initial test incorrectly required a cherry child even for unary roots after the leaf-and-fork move. The corrected test applies that restriction to branching roots. These experiments cannot prove the upper bound.

## Verified checkpoint 57 · exact lowercase tree(3)

- [WeakExact.upper](TreeThree/WeakExact.lean) gives the universal upper bound. Together with [GreenStem.giroux](TreeThree/GreenStem.lean) it proves equality. [The indexed statement](TreeThree/WeakIndexed.lean) needs no internal maximum or enumeration. The [short review file](CheckWeak.lean) displays both claims directly.
- The proof covers six and seven binary representatives including moves below budget. [Two layers](TreeThree/WeakLayers.lean) give sharp bounds at the small allowances actually needed. A single row above them sometimes varies in the stem and sometimes in the long arm. [The corrected encoding](TreeThree/WeakStemBase.lean) separates those cases. [The path argument](TreeThree/WeakPathsCharge.lean) handles all interleavings by constructing two separate extensions of a nonpath prefix.
- The [research note](paper/weak-tree.pdf), [source](paper/weak-tree.tex) and [companion proof](WeakOpening.md) explain which auxiliary estimates differ in Lean. No priority claim or independent review is implied.

## Verified checkpoint 58 · two consecutive sizes in uppercase TREE(3)

- [WeakBlock.last, split and jump](TreeThree/WeakBlock.lean) show that the last frame with a single varying branch has nine vertices. It is turn 844,424,930,131,971. The next tree uses all 844,424,930,131,972 vertices. The triple allowance after removing the fixed pattern and root is 844,424,930,131,967.
- Two builds using a shared external dependency cache produced identical reports. The full run passed 1,653 distinct axiom checks, the two focused statements and the three regression programs. The 39 new Lean modules contain 4,470 lines. The total project extension now contains 76,527 lines across 623 files.
- The uppercase interval is unchanged. The indexed experiments and proofs O67–O75 record the gains and limitations.

## Verified checkpoint 59 · cuts within the triple game

- For a shared allowance of at least 20, [Trio.stages](TreeThree/TrioLength.lean) decomposes a longest framed triple game into consecutive optimal parts with zero, one and at least two singleton components. [The proof](Trio.md) uses pruning and an encoding of three residual cases to rule out an unaffordable late move. The [last sizes](TreeThree/TrioFinal.lean) in the three-colour game are 11, 10 and 8. No exact turn numbers for those endings follow yet.

## Verified checkpoint 60 · raising both local lower estimates

- First duplicate arbitrary trees. Then use a branch point to separate outer markers and use decreasing stems for further restarts inside each marker. Finally reserve the second and third parts of the triple game. [Trio.comparison and Trio.arithmetic](TreeThree/TrioInterval.lean) show strict gains over checkpoint 53 for both the symbolic and arithmetic endpoints. See [the iteration counts](Trio.md#a-longer-play).

## Verified checkpoint 61 · the last flag and a smaller upper estimate

- [SelfPaid.manyPaid](TreeThree/SelfPaidRaise.lean) keeps the previous auxiliary prefix, encodes the marked play and uses a remaining flag to gain more steps. [SelfPaid.constraint and exactGrid](TreeThree/SelfPaidBound.lean) invert the new constraint on possible scores. Both upper estimates strictly decrease. The user-facing [upper proof](Trio.md#a-smaller-ceiling) identifies what would still be needed to claim optimality.

## Prior work correction · 24 December 2026 UTC

- The [prior-work review](PRIOR_ART.md) found that a 6 December note already gives an exact weak tree(3) proof using a Python case check. The equality is [Giroux's Conjecture 10](https://arxiv.org/pdf/2601.19658#page=7). Checkpoint 57 supplies a Lean verification. The [revised paper](paper/weak-tree.pdf) credits both sources. One legal opening and the single-branch game beginning on move 12 also appear in the 20 December revision of *Two bounds for TREE(3)*. Our necessity statements concern every optimum.
- [Project instructions](AGENTS.md) now call for a separate agent to check prior work for each discovery and record possible reviewers, with no automatic outreach. The review does not establish priority.

## Verified checkpoint 62 · a strict comparison at the same ordinal input

- [Fourth](comparison/Fourth.lean) uses the paper's available fourth row. [Ladder](comparison/Ladder.lean) goes further with 422,212,465,065,981 paired rows after the first weak game. A larger affordable argument alone leaves numerical dominance unsettled.
- [Surplus](comparison/Surplus.lean) retains the terminal clock. [Cascade](comparison/Cascade.lean) carries the reserve across every instruction. At the stated December guarantee $Z$, even $\lfloor Z/2\rfloor+1$ applications of the same hierarchy's level-six function leave room for the whole opening. [Compare](comparison/Compare.lean) takes the maximum over all funded positive inputs. No monotonicity in the argument of a transfinite level is required.

## Verified checkpoint 63 · equivalent Lean models

- [Two translations and a joint theorem](comparison/Linked.lean) establish equality of the two uppercase and weak functions at all natural arguments. This transports the exact weak value and proves a single interval using both projects. The [proof and build guide](Comparison.md) explains which numerical comparisons remain open.
- Two builds using a shared dependency cache gave matching [main reports](verification.txt) and [comparison reports](comparison/verification.txt). The core extension now has 79,863 lines in 655 Lean files and 1,738 distinct main axiom checks plus the two focused statements. The eight-file comparison adds 888 lines and 22 separate checks. See [source counts](tools/counts.txt). The external archive is a separately downloaded dependency.

## Verified checkpoint 64 · six compulsory blocks

- [Every optimum](TreeThree/TrioMoreFinal.lean) has six consecutive blocks starting immediately after turn 844,424,930,131,971. Their last moves have 14, 13, 11, 12, 10 and 8 vertices. Each new block and the next game start at full allowance. The [exchange](TreeThree/TrioMoreCut.lean) permits several incomparable minimal shapes.
- An edge can replace a singleton for one extra vertex. The [unframed formula](TreeThree/TrioMoreNatural.lean) reduces the triple length from allowance 27 onward to two stricter maxima and the weak function. The larger arguments of these functions remain unevaluated.

## Verified checkpoint 65 · a full successor at the paper's lower estimate

- A [duplicated tag](comparison/CombClock.lean) buys variable clock widths without increasing the initial price. The previous clock pays for the new one. [Recolouring and reflection](comparison/Carrier.lean) place the physical simulation inside the two-branch stage. [PhaseBudget](TreeThree/PhaseBudget.lean) independently funds more local jumps and retains both finishing games.
- Counting counter increments alone leaves fewer than $Z$ guaranteed iterations after shifting the seed from 20 to the December lower bound $Z$. [Counting the stack as well](comparison/Diagonal.lean) covers at least $Z+\lfloor(\log_2 Z)/4\rfloor$ calls at $Z$. [Direct.manuscript](comparison/Direct.lean) proves the full successor comparison. The [review](PRIOR_ART.md#full-successor-comparison) found earlier stack and clock constructions. Priority for the full inequality remains unknown.

## Verified checkpoint 66 · both endpoints move inward

- [Sharper](comparison/Sharper.lean) charges each reset to its preceding low block. Four initial calls bound the spelling of a smaller outer index. This gives a strictly smaller ceiling at the same argument used in the manuscript's main upper estimate.
- [DoubleTax](TreeThree/DoubleTax.lean) bounds the number of extra turns forced in an auxiliary game, then inverts two costs on the endgame score grid. Even applying the previous cost to the new local ceiling as many times as the ceiling itself stays within the old one.
- [Fusion.interval](comparison/Fusion.lean) strictly improves both ends of checkpoint 63. [The proof guide](Fusion.md) distinguishes the arithmetic upper estimate from the symbolic bounds. A [separate prior-work search](PRIOR_ART.md#tighter-interval-and-six-compulsory-blocks) identified antecedents and possible reviewers. No outreach.
- On 24 December 2026 UTC, two working copies sharing the package cache produced matching [core](verification.txt) and [external](comparison/verification.txt) reports. There are 1,776 main checks, two focused checks and 52 comparison checks. The [source report](tools/counts.txt) counts 81,579 lines in the 665-file extension and 2,443 lines in the 14-file comparison. No downloaded source from the comparison archive is included.

## Verified checkpoint 67 · counting the surviving shapes

In the two remaining [unordered triple games](Refinement.md#what-remains-after-the-one-colour-block) the allowance is shared. Independent pruning forces a rectangle of affordable shapes. [TrioNext.actual](TreeThree/TrioNextFinal.lean) permits a reordering after roughly one third of the first game in which we count all shapes with two arms larger than three, then optimize the rest. By halfway the exact remaining length is a count. [The one-layer test](TreeThree/TrioNextLayer.lean) detects affordability without knowing the optimum. [The adaptive rule](TreeThree/TrioNextAdaptive.lean) works with an upper estimate on the remaining length. A forced split at the first three-vertex arm remains open.

## Verified checkpoint 68 · a clock at omega squared

[NestedClock](comparison/NestedClock.lean) places paired tags at successive layers under the old linear price. [Square](comparison/Square.lean) funds the changes of register. [Refined.full](comparison/Refined.lean) beats the full $F_{\omega^2+1}(Z)$, at the same manuscript lower input $Z$ as checkpoint 65. [ExtraWidth](TreeThree/ExtraWidth.lean) trades part of the initial seed for extra rows, and [ScoreRun](TreeThree/ScoreRun.lean) lets this improve even the previous rounded lower estimate by many full iterations of the score.

## Verified checkpoint 69 · the entire upper family

[TaxNext](TreeThree/TaxNext.lean) lowers both the symbolic and the arithmetic ceiling. [ScoreCost](comparison/ScoreCost.lean) controls a complete endgame by the first diagonal of the finite growth hierarchy. [Compact](comparison/Compact.lean) separates spelling length from access cost. We first combined estimates at three inputs. The final proof uses a bounded minimum to cover all larger inputs. [Refined.paper](comparison/Refined.lean) therefore improves every upper estimate on page 63. [Refined.separation](comparison/Refined.lean) compares both rounded endpoints directly with checkpoint 66. The full [derivation](Refinement.md) preserves the different conventions at limits.

## Verified checkpoint 70 · a second source correction and a translation

A wider GitHub search found [Dstty's complete Lean proof](https://github.com/Dstty/weak-tree3/releases/tag/v2.0.0) of the weak value from 22 November 2026. We updated the [note](paper/weak-tree.pdf), README and [credit record](PRIOR_ART.md#other-formalizations). Phyrion1343 already uses that result for a separate uppercase bound. [Address.upper](address/Bridge.lean) proves the same hypothesis on prefix-closed address lists with only the three standard axioms. The uppercase intervals remain unranked against each other. Agents reviewed each discovery for earlier work. No one was contacted.

**Verification on 24 December 2026 UTC.** Two runs gave identical [core](verification.txt), [comparison](comparison/verification.txt) and [address](address/verification.txt) transcripts. The first checks 1,824 declarations plus two focused weak statements. The second checks 81 declarations against the pinned archive. The last checks the external premise on its own. The [size report](tools/counts.txt) separates these components.

## Verified checkpoint 71 · a single surviving shape

[RayShape.criterion](TreeThree/RayShape.lean) detects a path or a star from any single size between 3 and $n-2$. The [review](PRIOR_ART.md#a-single-size-forces-a-path-or-star) distinguishes this from earlier results counting leaves of binary trees.

## Verified checkpoint 72 · one count for the rest of a block

The first six-block calculation left two games of unordered triples. At the former one-third threshold there was still a one-arm optimization. [One count and a test](Counting.md) now give the entire continuation length, with improved constants of 16 and 20 in place of 46. If some shape at the allowance survives and the intermediate size test passes, [every optimum](TreeThree/TagTailOrder.lean) uses all outsiders before a fixed descending chain. The cheap count $C$ gives the peak $C+b$ and the suffix length $2C+b+1-s$. [Examples](tools/suffix_examples.py) illustrate it and show why an arbitrary legal prefix cannot support an unconditional parity conclusion. The general example is a paper argument. The [earlier doubling arguments](PRIOR_ART.md#counting-the-end-of-a-residual-game) deserve credit.

## Verified checkpoint 73 · recognizing the first move

The [first move](TreeThree/TagPeakFirst.lean) is determined up to mutual embedding by the set of shapes at the next cost in a longest Pair or Three play. Two specific extensions suffice to test an opening candidate. [The proof](Counting.md#two-tests-for-the-first-move) handles repeated arms. [The prior-work check](PRIOR_ART.md#recovering-the-initial-move-in-pair-or-three) identifies the single-tree predecessor in this project's earlier work. We do not know which openings pass.

## Verified checkpoint 74 · two reversals at small ordinal indices

[Normalize](Normalize.md) proves two changes of order for the growth conventions under study, with the structural function imported and the other rules modeled locally. The proposed generalization below $\omega^\omega$ is a draft. [The review](PRIOR_ART.md#pointwise-comparisons-below-omega-to-the-omega) also located Hayashi's independent interval in a Hardy hierarchy and an exact result on uniform shifts. Neither full comparison has been settled. The numerical bounds for uppercase TREE(3) are unchanged.

**Verification on 24 December 2026 UTC.** Two working copies sharing dependency caches gave identical [core](verification.txt) and [comparison](comparison/verification.txt) reports, with 1,886 main declarations, two focused weak results and 93 comparison checks. The [source count](tools/counts.txt) separates the 85,037 lines of core extensions from the 4,278 lines of the comparison. The [index](RESEARCH.md) records 213 routes, including failures and draft arguments.

## Verified checkpoint 75 · a longer guaranteed play

A guard from the optimal weak game permits [all tag rows](TreeThree/GuardPair.lean). The [three-arm version](TreeThree/GuardTriplePlay.lean) fits the first unresolved allowance with one vertex left. Two more Pair stages raise the [reserve](TreeThree/GuardWidth.lean). The [four-child clock](comparison/CubeBuild.lean) supplies $F_{\omega^3}$ for the original linear fee. [Fresh.full](comparison/Fresh.lean) beats $F_{\omega^3+1}(Z)$ at the full 20 December input. [The review](PRIOR_ART.md#four-way-markers-and-the-register-clock) records earlier separator and spine constructions.

## Verified checkpoint 76 · two improvements to each upper estimate

[Trim](comparison/Trim.lean) and [TrimSeed](comparison/TrimSeed.lean) charge more growth per initial turn and lower the call threshold from four to three. [TaxLeap](TreeThree/TaxLeap.lean) and [its second diagonal](TreeThree/TaxLeapFinal.lean) reduce the local ceiling twice, including its arithmetic version. [Fresh.separation](comparison/Fresh.lean) proves both rounded endpoints improve on [4a069b9](https://github.com/donutdan4114/tree-3/commit/4a069b9). [Iteration](comparison/Iteration.lean) gives the stronger comparison with the December family at the same ceiling. [Proof guide](Fresh.md) · [Review](PRIOR_ART.md#three-successive-diagonal-iterations-of-the-endgame-score)

**Checks on 24 December 2026 UTC.** Two working copies sharing dependency caches gave matching reports for [1,957 main checks and two focused weak results](verification.txt), [141 comparison checks](comparison/verification.txt) and [source counts](tools/counts.txt). The exact value of TREE(3) remains open.

## Verified checkpoint 77 · recovering the first two triples

[SecondMin.opening](TreeThree/SecondMin.lean) covers Pair and Three including allowances 7 and 9. Two longest plays with at least two moves agree on their ordered first two shapes exactly when they agree on which shapes occur at cost $t+2$. [Ten tests](TreeThree/SecondTen.lean) suffice for one candidate at the actual Three start. [The third cost](TreeThree/SecondThird.lean) is also full even with arbitrary exclusions above that cost. The selected shapes remain unknown.

## Verified checkpoint 78 · six omissions

[OpeningSix.sharp](TreeThree/OpeningSix.lean) proves that a full Three opening at $t\ge10$ with $3$ not dividing $t$ excludes at least six shapes one vertex larger. Two different sizes of stars, one repeated, attain six. [OpeningSix.ceilingMax](TreeThree/OpeningSixCap.lean) gives the maximum when the allowance stops there. [SecondCap](TreeThree/SecondCap.lean) reduces the case of two increases to minimizing two omission counts. This does not sharpen the interval for uppercase TREE(3).

## Verified checkpoint 79 · a preliminary game inside Three

On 24 December 2026 UTC the clean arm64 macOS checkout at d939f6c reproduced the main 2,037 axiom checks and two focused statements, 141 comparison checks and the address bridge byte for byte. Python 3.11.2 passed 236 research entries, 2,754 links and the finite regressions. Lean 4.19.0 and the original dependency lock are unchanged.

[GuardPrefix.prepend and actual](TreeThree/GuardPrefix.lean) fit a cost-five preliminary game into three forks sharing the first tag. It earns one move plus a full weak game at parameter three. The first triple costs exactly the available allowance. The argument is a construction, with no claim of optimality. [PrefixWidth.surplus](TreeThree/PrefixWidth.lean) gives more than seven iterations of the earlier growth rule on the previous reserve. [Prefix.separation](comparison/Prefix.lean) transfers this to a strictly larger rounded global lower bound while retaining the previous upper bound. [Guide](Prefix.md) · [earlier constructions and reviewers](PRIOR_ART.md#three-forks-before-two).

The expanded verification passed 2,066 main axiom checks, both focused lowercase statements and 149 comparison checks. See the [main](verification.txt) and [comparison](comparison/verification.txt) transcripts. The address proof is unchanged.

## Verified checkpoint 80 · resetting the leaves

On 24 December 2026 UTC, [GraftTag.order](TreeThree/GraftTag.lean) separated two tags by counting the children that can contain the earlier varying tree. [GraftRows.bound](TreeThree/GraftRows.lean) resets the leaf count independently at each change of tree. Every tick pays for a complete Pair game. [GraftWidth.surplus](TreeThree/GraftWidth.lean) exceeds the previous reserve after $w(281474976710652)-3$ applications of the countdown. [GraftClock.separation](comparison/GraftClock.lean) verifies the strict gain in the full lower bound with the same upper bound. The [guide](Graft.md) gives the allowances. The opening of an optimum is still unknown.

The integrated runs passed 2,102 main axiom checks, both focused lowercase statements and 160 comparison checks. [Antecedents and questions](PRIOR_ART.md#resetting-the-leaves) include the earlier star construction and diagonal iteration.

## Verified checkpoint 81 · compulsory triples and a larger lower bound

24 December 2026 UTC. In uncapped Three, [BinaryDelay.actual](TreeThree/BinaryDelay.lean) delays every entirely binary move in every longest play. [Insertion after this delay](BinaryDelay.md) forces all such shapes below a tower of 844,424,930,131,937 twos at the actual start. This answers a family of membership questions. The Lean proof does not settle the first triple.

[Several counters](GraftVectors.md) now have a Lean proof with paths and stars. [VectorClock.separation](comparison/VectorClock.lean) gives a strictly stronger global lower bound. One phase covers the previous reserve and 281,474,976,710,642 further phases fit. The upper endpoint is unchanged. [FourthFan](TreeThree/FourthFan.lean) independently verifies the three local extensions used in the fourth-move draft.

The main and comparison runs passed 2,191 and 170 axiom checks respectively, plus both focused lowercase statements. The unchanged address transcript still matches the local reproduction. See [the searches](PRIOR_ART.md#compulsory-triples) and [fixed-input comparison](PRIOR_ART.md#the-variable-dimension-comparison).

## Verified checkpoint 82 · a forced star opening without a cap

24 December 2026 UTC. [StarOpening.uppercase](TreeThree/StarFinal.lean) describes the original tree on turn 844,424,930,131,972 in every longest game. [StarBridge.block](TreeThree/StarBridge.lean) locates the optimal Three list in order. Its first triple is forced up to shape. Two stars have $2^{48}$ vertices, one has $2^{48}-1$. At the next cost **exactly six shapes are missing**, precisely those containing the first triple. [StarOpening.actual](TreeThree/StarOpening.lean) uses the growing game throughout.

[OneArm](OneArm.md) gives a larger family of compulsory triples. [Balance](Balance.md) proves every arm contains the smaller star for the first $t=844424930131967$ moves. The two spare vertices in the opening cannot be on the same arm. [The third exchange](StarOpening.md) forces them to be new root leaves. For the shared preliminary play, the initial suggestion to include the zero-fork layer led to a singleton and a failed strict-size condition. Stopping after the one-fork layer preserves the needed length. [StarWarm.combRow](TreeThree/StarWarmPayload.lean) checks that correction.

The main run passed 2,338 axiom checks and both focused lowercase statements. No change to either global bound from checkpoint 81. See the [searches and reviewer questions](PRIOR_ART.md#the-proposed-star-opening). The first unresolved choice in this block is now the second triple.

## Verified checkpoint 83 · thirteen entries for the following turn

24 December 2026 UTC. [StarList.uppercase](TreeThree/StarListFinal.lean) restricts turn 844,424,930,131,973 in every longest play, with the same frame as the previous turn. The [explicit list](Thirteen.md) has seven entries with equal arm sizes and six with consecutive sizes. It covers every optimum. We do not know which entries are attained. [StarDelay](TreeThree/StarDelay.lean) and [MiddleDelay](TreeThree/MiddleDelay.lean) extend the two opening exchanges to a whole prefix, forcing two further classes of shapes to occur. The first allows an arbitrary third arm with two smaller stars through total cost $t+2^{999t}$. The second uses the full rank code at variable height. See the [internal reviews](PRIOR_ART.md#two-delays-after-the-stars).

The main verification passed 2,364 distinct axiom checks and both focused lowercase statements. The separate comparison and address results are unchanged. Neither global endpoint changed at this checkpoint. The next target is a shorter list or a decision on the memberships that distinguish its entries.

## Verified checkpoint 84 · eleven second moves and a smaller upper bound

24 December 2026 UTC. The [four cases](SecondStar.md#the-delay-checked-in-lean) now work after any prefix of fewer than $2^{999t}$ moves. [MixedDelay.early and forced](TreeThree/MixedDelay.lean) prove that both mixed nonstar triples are compulsory only later. [MixedList.uppercase](TreeThree/MixedList.lean) leaves five equal-size and six consecutive-size possibilities for the next move. The earlier [thirteen-entry list](Thirteen.md) and its finite tests remain as intermediate steps. [Review](PRIOR_ART.md#delaying-the-two-mixed-triples).

Independently, the two calculations in [Shift](Shift.md) lower the full upper bound. [ShiftTax](TreeThree/ShiftTax.lean) frees a tag to pay for a longer prefix. [RapidSeed](comparison/RapidSeed.lean) shortens the ordinal expression with the same three-call threshold. [ShiftClock.gap](comparison/ShiftClock.lean) proves $N\le H<S^{[H]}(H)\le U$ with $N=$ TREE(3), new bound $H$ and previous bound $U$. The global lower bound is unchanged. [Three reviews and overlap](PRIOR_ART.md#another-step-below-the-rounded-upper-bound).

The main verification passed 2,456 distinct axiom checks, both focused lowercase statements and the finite regressions. The pinned TreeBounds comparison passed 183 checks. The address result is unchanged. The remaining maxima are still unknown.

## Verified checkpoint 85 · common replay and a failed unary code

24 December 2026 UTC. [PrefixReplay](TreeThree/PrefixReplay.lean) checks the replacement and insertion argument with an arbitrary protected sequence and a suitable suffix code. The [mixed proof](TreeThree/MixedDelay.lean) now uses this theorem. [SevenKit](TreeThree/SevenKit.lean) proves the common padded comparison of two arm codes. [StarObstruction](TreeThree/StarObstruction.lean) shows why one attempted encoding of trees missing an elongated leaf cannot work even with no price limit. The verified list at this checkpoint still has eleven entries and neither global endpoint changes. The main checks passed for 2,489 declarations and both focused lowercase statements. The research checks covered 274 entries and 3,410 local links.

Two independent drafts would remove [four entries](SecondUpper.md) and [one more](CubeDelay.md). A separate [dichotomy](JointDelay.md) protects one family of shapes per optimum. It leaves open which family is protected. [The research index](RESEARCH.md#o--which-opening-can-attain-the-optimum) records O127–O132 including the two failed codes and the word obstruction. Individual coding lemmas have Lean proofs. The proposed six-entry list and dichotomy do not.

## Verified checkpoint 86 · six candidates and a word obstruction

24 December 2026 UTC. [SevenList.uppercase](TreeThree/SevenList.lean) eliminates the four nonstar upper extensions. [SixList.uppercase](TreeThree/SixList.lean) also eliminates the three unary extensions together. This leaves [six possibilities](CubeDelay.md#six-possibilities-for-turn-844424930131973) for turn 844,424,930,131,973 in every longest game. At the Three start all five newly excluded targets must occur after the first $2^{999t}$ moves. The proofs also cover eligible predecessors under the target. Neither global endpoint changes. We still lack the exact second move and the lengths of the residual games.

[WordObstruction](TreeThree/WordObstruction.lean) rules out reflections into words of uniformly degree-bounded elongated-leaf avoiders, independent of length. [WordEscape](TreeThree/WordEscape.lean) gives a linear-cost map when the elongated pattern is allowed in some outputs. The [two-family dichotomy](JointDelay.md) remains on paper.

A [fresh finite table](AfterStars.md#counting-and-identifying-the-short-list) distinguishes the six rows by the number of omissions at $t+2$ and by [three fixed questions](AfterStars.md#three-fixed-questions-on-six-rows). Removing $X^3$ rules out 201 and gives a minimum of 211 among 405 formal pairs. A separate agent reproduced the counts by a different enumeration. At this checkpoint the table and its attainability remain outside the Lean proof. The main checks passed for 2,596 declarations and both focused lowercase statements. The research checks covered 276 entries and 3,460 local links. See the [searches and limits](PRIOR_ART.md#counts-on-the-short-list).

## Verified checkpoint 87 · three questions for six candidates

24 December 2026 UTC. [SixTests.same](TreeThree/SixTests.lean) proves that in the uncapped Three block at the actual start two longest plays have the same second shape whenever they omit the same members of a fixed set of three triples. [The answer table](AfterStars.md#three-fixed-questions-on-six-rows) applies in both directions. The proof uses [arm comparisons](TreeThree/SixCompare.lean), [finite assignments](TreeThree/SixTable.lean) and [the layer criterion](TreeThree/SecondShadow.lean). The numbers of missing triples, the private questions and the seven-row calculation remain outside this verification. At this checkpoint no individual answer is verified. Neither global bound changes. The main checks passed for 2,608 declarations and both focused lowercase statements. The research checks covered 276 entries and 3,478 local links.

## Verified checkpoint 88 · two triples and one undecided question

24 December 2026 UTC. [Slot.delayed](TreeThree/SlotReplay.lean) protects arbitrary middle and upper markers beside the minimum star. [Slot.noMinimum](TreeThree/SlotMinimum.lean) rules out a second occurrence of that star as an entire arm before index $2^{999t}$. [Extra.delayed](TreeThree/ExtraReplay.lean) protects $EXQ$ for the complete tree $Q$ of edge height three. [Extra.question](TreeThree/ExtraDelay.lean) supplies the second test triple after the cut.

Together these leave [two possibilities](TwoRows.md) for turn 844,424,930,131,973 of every optimum. [TwoRows.answers](TreeThree/TwoRows.lean) proves two of the three test triples compulsory. The remaining question about $ZY^2$ exactly distinguishes the two possibilities. The [count of 212 common presences](TwoRows.md#what-the-remaining-question-controls) is a finite calculation. [Independent reviews](PRIOR_ART.md#the-last-two-second-rows) include a singleton boundary case in enlarging the markers. Neither full bound changes at this step. Main verification passed for 2,662 declarations and both focused lowercase statements. The research checks covered 282 entries, 3,557 local links in 81 files, 23 finite programs and five opening diagrams.

## Verified checkpoint 89 · the second triple is forced

**24 December 2026 UTC.** [JointForce.uppercase](TreeThree/JointBridge.lean) identifies the three elongated stars on turn 844,424,930,131,973 in every longest three-colour game and allows two shapes for the next turn. [The exchange](Elongated.md) uses the third move as a further restriction on all subsequent moves. [All three questions](TreeThree/JointSecond.lean) now have compulsory answers. The separate [finite calculation](TwoRows.md#what-the-remaining-question-controls) gives 35 omissions at $t+2$. The [delayed family](TreeThree/JointThird.lean) settles the $EYQ$ branch of O131 for all small $Q$. [Independent reviews](PRIOR_ART.md#the-forced-second-triple) cover the two arguments. Neither full bound changes. Main verification passed for 2,733 declarations and both focused lowercase statements. The research checks covered 287 entries, 3,623 local links in 82 files, 23 finite programs and five opening diagrams.

## Verified checkpoint 90 · the third triple is forced

**24 December 2026 UTC.** [The next exchange](ThirdStar.md) starts with just two extra moves. Duplicating a long initial segment then pays for the entire remaining replay. [DoubleStar.uppercase](TreeThree/DoubleStarBridge.lean) determines the third triple in every optimum, a larger star beside two elongated stars. [Lean](TreeThree/DoubleStarLayer.lean) fixes membership through $t+3$. [Direct counting](tools/short_list.py) gives losses 41 and 211, strictly worse than two competing capped openings. The exact block length remains unknown. Neither global bound changes. Verification passed for 2,777 declarations and both focused lowercase statements. [Independent checks](PRIOR_ART.md#the-third-triple-and-the-two-copy-exchange).

## Verified checkpoint 91 · the first unmarked triple

**24 December 2026 UTC.** [The new division](MarkedBlock.md) gives an exact equation for the length of Three at its actual starting allowance. After $AEE,YYY$, every optimum plays an optimal product ending in $EYY$, then an optimal unmarked remainder avoiding $AEE$. Only the allowance passes between the two. [Lean](TreeThree/MarkedLength.lean) proves this order using [affordability at the first unmarked triple](TreeThree/MarkedOffer.lean). The maxima themselves remain unknown. Neither global bound changes. The audit passed 2,806 axiom checks and both focused statements. The research check covered 300 entries, 88 notes and all five diagrams. [Independent review](PRIOR_ART.md#the-cut-at-the-first-unmarked-triple).

## Verified checkpoint 92 · two more divisions

**24 December 2026 UTC.** [Lean now divides the product itself](TreeThree/MiddleLength.lean) into three independently optimal parts. The first runs from $ZYY$ through $U(E)YY$. Then the upper is fixed at $E$. Both remaining arms finish all their strictly larger pairs before one becomes $Y$. [The last part](TreeThree/MiddleSingle.lean) has one varying tree. [The earlier two-target problem](FreeTargets.md) is resolved without separate size ceilings. The [audit](verification.txt) passed 2,905 checks plus the two focused statements. All four lengths in [the new equation](MiddlePairs.md) remain to be evaluated. Neither global endpoint changes.

## Verified checkpoint 93 · exactly two spare vertices

**24 December 2026 UTC.** [Every longest pair game splits in the required order from two spare vertices](PairThreshold.md). With one spare [every optimum violates that order](TreeThree/PairStartSharp.lean). This settles the applicability of the pair division at the first input of the proposed five-row reduction. The length remains unknown. [A different early sequence](TreeThree/OneSpare.lean) verifies the one-variable supply with a single spare vertex. [Source checks](PRIOR_ART.md#the-sharp-pair-threshold) found close precedents for the method. Neither global bound changes.

## Verified checkpoint 94 · the one-cover rule and two complete rows

**24 December 2026 UTC.** [The upper cut now applies above a variable least upper](TreeThree/LeastOffer.lean) under closure and the small-size and cover conditions in [the proof note](OneCover.md). [A different argument](TreeThree/OneCoverOpen.lean) forces a first cover when just one exists and only one extra vertex is available. This proves [one fixed row](TreeThree/OneCoverRow.lean) and [two successive rows](TreeThree/OneCoverTwo.lean) for the chain cases under the stated assumptions. [Separate reviews](PRIOR_ART.md#one-cover-and-two-successive-rows) found related protected comparisons and vector rows. The application to the upper shapes in part III of the five-row proposal, the pair lengths and the other compulsory games remain open. The full interval is unchanged.

## Verified checkpoint 95 · two parents over the large star

**24 December 2026 UTC.** [The fourth triple](FourthStar.md) is forced on original turn 844424930131975. The alternative would leave two [entire optimal rows](TreeThree/UpperStepsThin.lean). [A short replacement](TreeThree/UpperStepsLong.lean) keeps them both while gaining a move. [The remaining strict game](TreeThree/UpperStepsFourth.lean) now has every occurrence of $E$ at depth one. [Prior work](PRIOR_ART.md#the-fourth-triple) includes the longer exchange proposed here earlier. This proves the first shape comparison of the five-row proposal. The other comparisons and the underlying pair lengths remain open. The full bounds are unchanged.

## Verified checkpoint 96 · two leaves beside the large star

**24 December 2026 UTC.** [Turn 844424930131976 is forced](FifthStar.md). Three separately optimal pair games follow a remaining block with a single side tree. [Their starting allowances](TreeThree/SideStepsLength.lean) depend on preceding lengths. [The shorter replacement](TreeThree/SideStepsLong.lean) preserves a whole pair row and gains one turn. [The source review](PRIOR_ART.md#the-fifth-triple) records both versions. The single-side length, the pair function and the unmarked remainder remain open. The full interval is unchanged.

## Verified checkpoint 97 · five successive pair games

**24 December 2026 UTC.** [FivePair.product](TreeThree/FivePairProduct.lean) gives $F^5(2)-2$ for the entire product at $t+2$. The five steps use just the middle pair function $a(r)$ at $2b+r$, with $F(r)=r+1+a(r)$. [The last two individual terms](TreeThree/SingleSideBridge.lean) on turns 844424930131977 and 844424930131978 form one of two patterns. [Both are attained](TreeThree/SingleSideAttain.lean) in unrestricted Three and give the same pair allowances. Every longest Three play has [five separately optimal rows](TreeThree/SingleSideRows.lean). The general claim in part II of the original note is unnecessary here. See [the calculation](FivePair.md) and [independent review](PRIOR_ART.md#five-complete-pair-rows). The first length $a(2)$, its later inputs, the unmarked game and the remaining compulsory games are unresolved. Neither global bound changes.

## Verified checkpoint 98 · ten pairs and a one-pair test

**24 December 2026 UTC.** At the first input $2b+2$ of the five-row formula, [four shapes](TreeThree/StrictSeeds.lean) give [ten distinct strict pairs](TreeThree/StrictSeedsTen.lean). Every longest play uses all ten. The [test at cost $2b+3$](StrictSeeds.md) recognizes an opening of two double elongations by absence of a particular larger pair. This specializes [the earlier insertion argument](TreeThree/TagPeakLayer.lean). See [the source review](PRIOR_ART.md#the-first-pair-at-two-spare-vertices). The result leaves the membership question and the lengths open. Neither global estimate changes.

## Verified checkpoint 99 · the first pair is forced

**24 December 2026 UTC.** [Two double elongations](InsideOpening.md) beat every other opening of the first pair game using an unrestricted comparison. Starting at $2b+2$, a protected prefix followed by four moves per old strict tail move defeats each of the other nine candidates. [The one-pair test](StrictSeeds.md) is settled. [Inside.uppercase](TreeThree/InsideBridge.lean) gives the two corresponding shapes of turn 844424930131979 with their preceding patterns. [Inside.length](TreeThree/InsideLength.lean) removes the choice of opening from the first pair calculation. The remaining strict and single-tree maxima are still unknown. See [prior methods and reviewers](PRIOR_ART.md#forcing-the-double-elongations). Neither global estimate changes.

## Verified checkpoint 100 · a compulsory family throughout five rows

**24 December 2026 UTC.** The strict part of every pair row has [at least $3+2^{1000t}$ terms](TreeThree/InsideDepth.lean). [Lean proves](TreeThree/InsideFiveBridge.lean) that every middle tree up to size $V=b+5+2^{1000t}$ occurs with $Y$ and each of the five different fixed uppers in every longest TREE(3) history. This includes the complete configurations in [InsideFull](TreeThree/InsideFull.lean) through $20t+1$ full levels. [The recurrence for the compulsory count](InsideFive.md) is paper arithmetic checked on small cases. The first strict continuation starts with [two known sizes](TreeThree/InsideNext.lean). Its shapes, the added lengths at larger sizes and the other maxima remain open. See the [source review](PRIOR_ART.md#compulsory-families-in-five-rows). Neither global bound changes.

## Verified checkpoint 101 · forced order in all five single-tree segments

**24 December 2026 UTC.** [The avoidance code](TreeThree/FanFinal.lean) preserves a limit on the number of nonleaf children at degree-$d$ sites. [Three comb tests](TreeThree/FanBound.lean) and [the pruning exchange](TreeThree/FanPay.lean) force an exact split in the whole middle class from $s\ge1000d$, $d\ge7$. [Every optimum](TreeThree/FanOrder.lean) has $d$ nonempty descending blocks. Each is optimal at its actual start and spends that allowance on its first move. [The positional correspondence](TreeThree/FanRows.lean) gives five such segments in every longest original play, totaling $1,407,374,883,553,270$ blocks. See [the recurrence](FanCut.md) and [source review](PRIOR_ART.md#descending-levels-in-five-rows). The strict prefixes, fixed-level lengths and unmarked remainder are open. The run passed 3,375 main axiom checks, both focused lowercase statements and all 34 research programs. Neither global bound changes.

## Verified checkpoint 102 · a larger global lower bound

**24 December 2026 UTC.** [Nested counters](NestBound.md) choose both depth and dimension from the growing allowance. Two families of extra children and one six-vertex marker suffice for all resets. [Lean at the actual input](TreeThree/NestPlay.lean) checks the first unresolved Three game with its growing budget. [One phase](TreeThree/NestWidth.lean) already covers the entire reserve from the earlier vector construction. The other 140,737,488,355,320 phases raise it further. [NestClock.separation](comparison/NestClock.lean) proves that even $b$ applications of the score to VectorClock.low fall strictly short of the new global lower endpoint, where $b$ is the new reserve. The [upper endpoint](Shift.md) is unchanged. The comparison passed 194 checks and the main audit passed 3,421. See the [source review](PRIOR_ART.md#nested-counters-with-variable-depth). This gives no exact value for either remaining game.

## Verified checkpoint 103 · a compulsory second pair and the ninth triple

**25 December 2026 UTC.** After two double elongations, [the shorter arm of the next pair](TreeThree/AfterSpikeFirst.lean) must itself be a double elongation. The eight locally legal partners with this arm reduce to [one in every optimum](AfterSpike.md). A single active branch ending with three tips wins. The comparison retains both sorts of surviving pairs and uses four copies per term, with no cap on the suffix. [AfterSpike.length](TreeThree/AfterSpikeForced.lean) removes that decision from the length calculation. The main run passed 3,521 axiom checks, both focused statements and all 36 research programs. The strict residual from $2b+4$, the single-tree levels and the later games remain open. [AfterSpike.allNine](TreeThree/AfterSpikeBridge.lean) now links nine consecutive positions in the original game, ending at turn 844,424,930,131,980. [The source review](PRIOR_ART.md#the-second-strict-pair) distinguishes earlier constructions from this universal result. Neither global estimate changes.

## Verified checkpoint 104 · a compulsory third pair and a long delay

**25 December 2026 UTC.** At $2b+4$ a longest play must use $(M_0,M_0)$. At $2b+5$ it must use a double elongation and one free arm with $b+4$ vertices. [The first-occurrence proof](Delay.md) excludes every smaller free arm throughout at least $2^{1000t}/4$ terms from the first of those two allowances. A stop at a proper predecessor protects the replay. [The transfer](TreeThree/DelayBridge.lean) fixes the tenth triple for each side and restricts the eleventh, through turn 844,424,930,131,982. [Finite enumeration](tools/delay.py) gives 46 local choices. Which can win and how long the residual lasts are open. The global bounds are unchanged. Verification passed 3,570 main axiom checks, two focused statements and the 37 finite research programs. [Review and sources](PRIOR_ART.md#the-third-strict-pair-and-the-delay).

## Verified checkpoint 105 · a full split after six pairs

**25 December 2026 UTC.** [Positions eleven through fourteen](TreeThree/SectorBridge.lean) have the common pattern $(B,A),(M,A),(B,T),(A,A)$ in a longest uppercase sequence. The [full split](Sector.md) proves that every optimum after the first six pairs consists of a high optimum followed by a low optimum at the allowance it inherits. The split applies for any compatible choice of $A,T$. [The linked totals](TreeThree/SectorLength.lean) have to be maximized over those choices. The [finite check](tools/sector.py) gives 13,474 compatible choices and reproduces a failed unary-parent starter. The maximum, individual lengths, and the identity of an optimal choice remain unknown. The global estimates are unchanged. The audit passed 3,643 main axiom checks, both focused statements and 38 finite research programs. [Related arguments and sources](PRIOR_ART.md#the-full-cut-after-six-pairs).

## Verified checkpoint 106 · a one-vertex extension and a final row

**25 December 2026 UTC.** [Every fifteenth move](TreeThree/TerminalBridge.lean) of the first Three block extends the thirteenth partner by one vertex, with the same side and colour data. In the first regional game the seventh pair is followed by [two separately optimal parts](Terminal.md#length-identity). The last part has $T$ in every pair and is exactly a game on a single variable tree. [A finite enumeration](tools/terminal.py) finds 116,361 triples of locally permitted partners. It leaves their optimality open. The global estimates are unchanged. The audit passed 3,696 main axiom checks, both focused statements and 39 finite research programs. [Overlap and possible reviewers](PRIOR_ART.md#the-eighth-pair-and-the-final-row).

## Parallel investigations · drafts and finite tests

- The [general scalar claim](FiveUpper.md) beyond the cases used for the verified formula and [the tail estimate](NarrowRays.md) for an arbitrary prefix are paper arguments.

- [The two proposed divisions](MiddlePairs.md) were verified at checkpoint 92. [Counting several chains](Rays.md) could reduce how much of an optimal prefix we need. These are separate paper arguments.

- [Two free targets](FreeTargets.md) and [tuple-indexed multiplicities](TupleCounters.md) are proposals. Neither is needed for the third move.

- The [seven-entry reduction](SecondUpper.md) now passes Lean. The [two sizes of pack](TwoRows.md#packing-three-arms-or-two) now handle the larger star without needing the missing markers.
- [Omission questions](AfterStars.md#questions-about-the-57-formal-rows) over the original 57 rows give positive teaching dimension two, adaptive depth 21 and a lower bound of 27 fixed tests. These finite checks give no identification lower bound for the reduced list.
- [After the stars](AfterStars.md) uses the necessary conditions on the first three moves in a finite test at the actual input. It initially left 57 candidates for the second move. The first two delays ruled out 44 of them. The later delays rule out another seven. Among 12,156 candidate pairs the least loss through the next three allowances is 201. Applying the same two delays to move three leaves [868 pairs](AfterStars.md#applying-both-delays-to-both-moves) and just one pair at 201. [The latest table](AfterStars.md#counting-and-identifying-the-short-list) excludes that pair.

- [The linear marker alternative](DegreeDelay.md) remains a draft. The [rank test](tools/rank_code.py) checks 115,600 ordered pairs including both list orders through size seven for the full-marker version. Lean checks the general full-marker theorem separately.
- The [alternative alphabet](GraftVectors.md#using-the-optimal-weak-tail) using an optimal weak tail is still a draft.

- [Fourth move](Fourth.md) gives an uncapped paper argument for full fourth cost and recovering three moves in Pair and Three for $t\ge30$. An internal review identified a missing case where a blocker has no exposed arm. Counting exclusive extensions excludes this case. The [local test](tools/fourth_fan.py) covers all 20,214 trees of sizes 8 through 13 and retains failures at sizes 5 through 7. The local lemma now passes Lean. Neither test verifies the exchanges.

- [Three tests](ThreeTests.md) would replace the ten at cost $t+2$ when a largest arm has size at least six. The original path choice failed. All corrected pairs passed the independent pruning checks. Individual answers at cost $t+2$ remain open outside the compulsory and excluded classes.
- [A smaller ordinal code](PRIOR_ART.md#a-possible-change-to-the-independent-ordinal-code) for a different hierarchy needs a repair for fixed points. It supplies no verified change to the interval.

- [The proposed two-step count](Shadow.md) is 40 omissions through the second increase at the actual Three start. [The three-step calculation](Lookahead.md) proposes 199 through the third with different winning openings. Full small cases at 14 and 17 and the stated boundary tests passed. A [second program](tools/compressed.py) now checks the reduced cases at the actual start directly. The exclusions and the shift from 45 passed a paper audit and still lack a Lean proof. [A proposed obstruction](Macaulay.md) distinguishes all sets from reachable ones. [Searches and limitations](PRIOR_ART.md#follow-up-on-the-three-capped-layers).

- [Equal-dimensional independent labels](Decomposition.md#equal-dimensions-and-independent-labels) reduce on paper to a labelled antichain theorem of León Sánchez and Ovchinnikov. The greedy list projects because a first offending vector could be improved by moving one unit from slack. Arbitrary antichains need not project. The resulting existence argument does not yet show every optimum is separated.

- [Profiles](ResearchProfiles.md) tests scheduling, averaging and the growth of trees between consecutive sizes. A particular capped game provides a counterexample to choosing the fewest immediate losses. [Automata](ResearchAutomata.md) uses a count of available extensions, with a 196-digit conditional jump after a particular reachable prefix. Optimality of the prefix is unknown.
- [Packages](ResearchPackages.md) and [chains](ResearchChains.md) preserve alternative arguments for the comparison now settled in checkpoint 21. [The research checks](tools/check_research.py) reproduce the finite cases. These notes are outside the Lean verification. See the [index](RESEARCH.md) for the failed attempts and what would justify another try.

## Open work

1. Evaluate u or the three earlier maxima that determine it. [Degree.md](Degree.md) proposes more degree separations, leaving the fixed-degree games open.
2. Resolve the [two remaining triple maxima](Fusion.md#six-compulsory-blocks). Evaluate the [product and remainder](MarkedBlock.md). Evaluate the [single-tree levels](FanCut.md) at the allowances reached. Use [the fivefold reduction](FivePair.md) to target the [strict pair game](PairThreshold.md) at two spare vertices. Use [the forced pair](InsideOpening.md) to restrict all later terms. Separate the contribution of terms beyond [the known size range](InsideFive.md). Evaluate the remaining strict and single-tree games and seek a recurrence with known initial data.
3. Find a [prefix meeting the active case](Counting.md) in every longest play, or build a globally optimal exception. The finite grid construction only gives a legal prefix.
4. Verify [the finite-exponent induction](Normalize.md) and compare the structural and norm-based hierarchies at actual inputs. Check the [prior results](PRIOR_ART.md#other-formalizations) first.

The source snapshot excludes downloaded tools, dependency caches and build products.
