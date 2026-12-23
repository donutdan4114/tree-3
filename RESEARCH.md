# TREE(3) research index

**Start here when resuming the search.** The exact value remains open. [Every optimum](Forced.md) starts with the same three moves up to colour and vertex names. Only two fourth moves remain. [The current interval](TreeThree/PayloadBound.lean) combines [variable fan widths](FanGuard.md) with a new upper expression from turn 5. The gap is unresolved. See O9–O12 for the next opening problem and E7–E8 for the distinction between forced phases and their unknown lengths.

[Checking the proofs](README.md#reproduce-the-verification) · [Chronological log](PROGRESS.md) · [Proof transcript](verification.txt) · [Result overview](Results.md)

This index groups attempts by question. The log records when results changed. **Lean** means a theorem for the stated model. **Test** means a finite computation. **Draft** means a written argument that still needs checking. **Open** identifies an unresolved step. A counterexample rules out only the stated shortcut. None of these labels establishes priority.

## Quick decisions for the next session

| If the aim is… | Start with | A useful next result would be… |
|---|---|---|
| Determine the answer | [E1, E3 and E4](#e--can-the-endgame-be-solved-separately) | Evaluate the remaining maximum, or prove matching bounds on $u$. |
| Go beyond the opening | [O9–O12](#o--which-opening-can-attain-the-optimum) | Test the proposed fifth and sixth moves after each of the two candidates. Check the failed multiset exchange first. |
| Improve the guaranteed length | [L7–L8](#l--how-much-play-can-we-guarantee) | Try resetting the maximum fan width with a new outer branch. Check the shorter opening pays for every reset. |
| Limit how long a game can last | [U3, U6 and U8](#u--what-prevents-the-upper-bound-from-being-sharp) | Preserve more information in the bag and tree parts. Test strictness at the real opening. |
| Look for a different method | [P1–P10](#p--can-another-area-of-mathematics-bypass-individual-moves) and the [failed shortcuts](#failed-shortcuts-worth-remembering) | Test it on reachable positions. Distinguish statements about a fixed prefix from statements about an optimum starting with no moves. |

### Conventions to check before comparing results

Use [Friedman's uppercase game](https://fomarchive.ugent.be/2006-March/010279.html). On turn $i$ one may use **at most** $i$ vertices. Roots may move, siblings are unordered and embeddings preserve colours, distinctness and lowest common ancestors. The first singleton removes its colour. In the two-colour phase, $W$ is the first unused turn when every tree must still contain a 0. The later endpoints $v,u,h$ have different restrictions. The final answer counts moves. See the [formal model](src/FriedmanOrderBridge.lean), [phase definitions](Opening.md) and [endgame formula](Joint.md). The weak one-colour function $w(x)$ used in lower bounds has a different starting budget from uppercase TREE.

## E · Can the endgame be solved separately?

| ID | Attempt and result | Evidence and next step |
|---|---|---|
| E1 | **Lean.** Split off the terminal tower and the comb phase. The full length equals a strictly increasing arithmetic function of $u$ in the relevant range. | [Bracket.formula and strict](TreeThree/Bracket.lean), [exact comb theorem](TreeThree/Optimum.lean). Evaluate $u$ or squeeze it to one integer. |
| E2 | **Lean.** Solve fixed fork counts via coordinate tuples and show that switching back and forth between layers cannot help. An odd boundary needed its own argument. | [Tuples](TreeThree/Tuples.lean), [odd case](TreeThree/OddBudget.lean), [comb notes](TopLayers.md). The earlier [direct estimate](CombUpper.md) and [layer proposal](FourFork.md) are historical. |
| E3 | **Lean.** Reduce $u$ to the game excluding monochrome combs. Separate nonbinary trees from binary noncombs at the required large budgets. | [Front](TreeThree/Front.lean), [BinarySplit](TreeThree/BinarySplit.lean), [replay argument](Noncomb.md). Need lengths of the remaining phases. |
| E4 | **Draft.** Split further by largest number of children. The proposed exchange has explicit conditions on the degree and start turn. | [Degree](Degree.md). Verify the replay cost and solve a fixed degree game. Separation alone still leaves a maximum. |
| E5 | **Lean.** Search terminates and the finite product represents the correct integer. Neither has been evaluated at the required size. | [Residual](TreeThree/Exact.lean), [product identity](Product.md), [horizon](TreeThree/Bracket.lean). Seek analytic elimination of whole sets of choices before computing. |
| E6 | **Lean.** Compare the final digits of TREE(3) and TREE(4) through the common endgame. | [Agreement](TreeThree/Agreement.lean), [hundred digits](TreeThree/Hundred.lean). This determines properties of the answer without locating $u$. |
| E7 | **Lean.** In every optimal play with at least three colours the last colour to appear on its own starts a permanent pure block exactly at $W$. Its first tree uses all $W$ vertices. | [Blocks.all](TreeThree/Blocks.lean), [why the boundary is exact](Forced.md#why-the-colour-change-is-permanent). This strengthens the information from the length identity in [Barstein, Theorem 5.4](https://hexagonmath.org/pdf/2612.03285v1#page=10). |
| E8 | **Draft and test.** Using equality in the monomial shadow bound suggests a recursive word for every optimal tuple play. It predicts exactly $(N+1)/8$ endings from turn $z$ for $N=2^z-1$ and a fixed final colour. | [Derivation](Decomposition.md), [13 small checks](tools/tuple_words.py). Verify the phase assumptions and the equality case of the shadow argument. The proposed counts do not evaluate $N$. |

## O · Which opening can attain the optimum?

A pair records turns 2 and 3. For example, $00$ is a root with one child of the same colour and $0(1,1)$ is a root with two children. Read paths from the root down. The names D and E in this section refer to openings, independent of similarly named upper-bound codes.

| ID | Attempt and result | Evidence and next step |
|---|---|---|
| O1 | **Lean.** Cover all starts including undersized choices by 18 pairs. An optimizer for $W$ among those pairs also works for every later endpoint. | [Pairs.cover](TreeThree/Pairs.lean), [OpeningLift.joint](TreeThree/OpeningLift.lean). This lets us compare pairs in the smaller colour game. |
| O2 | **Lean.** A sequence of comparisons reduces 18 to 10, then five, then **two**. D is $(00,0(1,1))$ and E is $(01,000)$. At least one works for all stages simultaneously. This step left open the possibility of ties. O10–O11 resolve this for the full game. | [Ten](TreeThree/OpeningHC.lean), [five](TreeThree/OpeningFive.lean), [two](TreeThree/OpeningTwo.lean). The older [written route](WOpening.md) uses a different intermediate list. |
| O3 | **Lean.** D wins the comparison. In the colour game $L(D)\ge 6+3L(E)$. A full longest play can start with D. For necessity see O10–O11. | [Proof guide](Single.md), [OpeningOne.gap and joint](TreeThree/OpeningOne.lean). The [early draft](WCompare.md) used different constructions. |
| O4 | **Lean.** Transfer the competing opening A to D using 23 preliminary moves and three copies per original move. Other transfers send F and G to C with at least five extra moves each. | [A to D](TreeThree/OpeningAD.lean), [F and G to C](TreeThree/OpeningGroup.lean), [C to B](TreeThree/OpeningCB.lean), [B to D](TreeThree/OpeningBD.lean). Reuse these comparisons where their hypotheses hold. |
| O5 | **Lean.** After E it suffices to handle 14 particular fourth moves. The test includes all smaller legal moves. A bound on E is equivalent to 14 inequalities from turn 5. | [Table](TreeThree/OpeningTable.lean), [renumbering](TreeThree/OpeningRename.lean), [OpeningFour.split](TreeThree/OpeningFour.lean). None of the 14 continuation lengths has been evaluated. |
| O6 | **Lean and separate drafts.** Fifteen preliminary moves and up to three copies per term settle eight rows. The same 26 preliminary moves with five copies per term work for J₁, J₂ and L₂. | [ESix](TreeThree/ESix.lean), [EThree](TreeThree/EThree.lean). The [earlier J proposal](ResearchChains.md) and [579,620 tested package pairs](ResearchPackages.md) have different hypotheses. |
| O7 | **Lean.** For K₁, K₂ and L₁ a 361-move prefix pays for 61 copies per remaining term. A common restriction separates the prefix from every code. | [K₁](TreeThree/EKOne.lean), [K₂](TreeThree/EKTwo.lean), [L₁](TreeThree/ELOne.lean), [transfer](TreeThree/EFunded.lean). Reuse K₂'s unchanged side trees when the forbidden pattern forces only one continuing marked branch. |
| O8 | **Lean.** After D, exactly 15 pairwise incomparable four-vertex rows cover every legal fourth move in the colour game. A shorter fourth move loses strictly. At least one row works for all phases including the full game. | [DFour](TreeThree/DFour.lean), [strictness](TreeThree/DFourStrict.lean), [DFour.joint](TreeThree/DFourLift.lean). A proof that a row maximizes the colour continuation is sufficient. |
| O9 | **Lean.** Thirteen of the 15 rows lose. After $F=01(1,1)$, 126 moves permit 22 copies of every remaining turn of each losing row. Only $F$ and $L=0111$ survive. | [DTwo.gap and tree](TreeThree/DTwo.lean), [three encodings](Forced.md#what-happened-to-the-thirteen-alternatives), [earlier experiments](AfterD.md). Compare the two continuations, allowing ties. |
| O10 | **Lean.** Every longest colour play begins with D up to isomorphism. Proper extensions rule out actual undersized representatives. | [DUnique.prefix](TreeThree/DUnique.lean), [Forced.colour](TreeThree/Forced.lean). Keep comparisons of actual histories separate from comparisons of representative scores. |
| O11 | **Lean.** Combine O9–O10 and E7 to force D and either F or L in every TREE(3) optimum after globally renaming colours. | [Forced.three](TreeThree/Forced.lean), [pictures](Forced.md). This neither gives equality of the alternatives nor proves that both occur. |
| O12 | **Draft.** A long preliminary sequence and a hierarchy of markers may force the largest blue-rooted term on turn 5 and a particular double stem on turn 6 in both families. | [Layered coding](Layered.md), [failed exchange](Layered.md#a-failed-stronger-exchange-and-the-remaining-question). Verify the opening budget first, then the small exceptions. |

## L · How much play can we guarantee?

| ID | Attempt and result | Evidence and next step |
|---|---|---|
| L1 | **Lean.** Diagonal Ackermann construction, lists of combs and repeated markers give arithmetic bounds. | [Construction](Construction.md), [markers](LowerDesign.md), [formal comparisons](TreeThree.lean). Keep these separate from bounds that use a one-colour maximum until an ordering is proved. |
| L2 | **Lean.** Beat the five-iteration benchmark and improve the two-depth schedule by using spare turns and a final one-colour game. | [Goucher comparison](Goucher.md), [Surplus](TreeThree/Surplus.lean). Earlier paper [markers](paper/markers.pdf) covers this stage. |
| L3 | **Lean.** Counters on a spine exceed the earlier two-depth and Deedlit expressions. Grouped counters then exceed the spine result including its last one-colour game. | [Spines](Spines.md), [size of the gap](TreeThree/SpineGap.lean), [grouped counters](TreeThree/SegmentBound.lean). The [spine paper](paper/spines.pdf) predates the next advances. |
| L4 | **Lean.** Use rows of arbitrary finite rank, then retain two final countdowns. Each of these advances exceeds repeated towers starting at the preceding bound. | [Formulas and clocks](Ranks.md), [Band.distance](TreeThree/BandBound.lean), [BandTail.distance](TreeThree/BandTail.lean). |
| L5 | **Lean.** Start with the full L4 score $P$. Sweep all ranks in descending order more than once. The new guarantee exceeds $P$ iterations of the tower operation starting at $P$. | [AfterBand.distance and many](TreeThree/AfterBand.lean). The allowed start rank is limited by a specific warmup cost. Test a higher rank after the first sweep has paid for it. |
| L6 | **Lean.** Extra branches of varying heights make independently resettable counters. A single sweep now chooses its rank from the current input. Starting from a value larger than the full L5 guarantee, even a repeated tower calculation falls short. | [Guard construction](Guard.md), [Guard.distance](TreeThree/Guard.lean), [interval](TreeThree/GuardWindow.lean). This is a strict gain in the weak-function lower bound. Strict change after projecting both earlier and current bounds onto endgame scores remains open. |
| L7 | **Lean.** Vary the number of leaves in a guard. A decrease in width allows a fresh run of all narrower widths. Starting at the full L6 guarantee $P$, the new lower bound exceeds even $P$ iterations of the tower of twos. | [Construction](FanGuard.md), [FanGuard.distance](TreeThree/FanGuard.lean), [FanWindow.bounds](TreeThree/FanWindow.lean). The strict comparison concerns explicit constructions. |
| L8 | **Draft.** Change the split opening so another branching vertex above the construction can reset the entire width budget. | [Outer branch](FanGuard.md#possible-extension-above-the-fans). Prove the crossing exclusions and recover the full L7 guarantee with less opening credit. |

## U · What prevents the upper bound from being sharp?

| ID | Attempt and result | Evidence and next step |
|---|---|---|
| U1 | **Lean.** Replace the remaining choices after a move by a simpler ordered set that can represent them. Termination and the link back to the game are proved. | [Verified recursion](UpperVerified.md), [Horizon](TreeThree/Horizon.lean). The [first draft](UpperResearch.md) uses different numerical rules. |
| U2 | **Lean.** Charge all parts of a move to one shared budget. The new upper estimate is no larger. Strict improvement holds on a small product example. | [Joint bound](Joint.md), [small example](TreeThree/JointBound.lean). Strict improvement for TREE(3) remains open. |
| U3 | **Lean.** A surviving product can be counted on both sides of a failure. On an $m$ by $k$ grid the old count is $\binom{m+k}{m}-1$. The new rule gets exactly $mk$. The difference is unbounded. | [Trim.gridFormula and triangular](TreeThree/TrimGap.lean). [Trim.sharp](TreeThree/TrimExact.lean) covers all sums and products built from empty and unit. Extending exactness to bags and trees remains open. |
| U4 | **Lean.** Invert the endgame by bisection and intersect the resulting interval with two early floors. | [Bracket.admissible and bounds](TreeThree/Bracket.lean). No proof that the interval collapses or that all its interior values are attainable. |
| U5 | **Lean.** Apply O2 to the upper recursion. Two terms of the 27-entry list suffice at the first step of the two-colour estimate. | [Formula](Joint.md#use-an-optimal-opening-before-taking-the-upper-bound), [OpeningCeiling.bounds](TreeThree/OpeningCeiling.lean). O3 removes the path, see U7. |
| U6 | **Lean.** Retain the constraints on earlier successful matches when a later comparison fails. The new recursion never exceeds the shared-budget recursion. | [Trim.cuts](TreeThree/TrimCuts.lean), [projection](TreeThree/TrimProjection.lean), [bounds](TreeThree/TrimBound.lean). Success on trees and bags still retains the whole original code. |
| U7 | **Lean.** D needs only the fork expression at turn 4. Intersect the resulting ceiling with the independent three-colour estimate and project onto attainable endgame scores. | [SingleCeiling](TreeThree/SingleCeiling.lean), [OpeningOne.bounds](TreeThree/OpeningOne.lean), [Window.bounds](TreeThree/Window.lean). No strict change to either projected endpoint has been proved. |
| U8 | **Lean.** A single integer at each blue terminal describes the green subtree beneath it in either remaining game. The same code bounds both. Intersect the resulting turn-5 bound with U7. | [PayloadOrder](TreeThree/PayloadOrder.lean), [PayloadCode](TreeThree/PayloadCode.lean), [PayloadBound.bounds](TreeThree/PayloadBound.lean). Missing comparisons can occur when a green arm enters a terminal payload. Strict improvement of the numerical ceiling remains open. |

## P · Can another area of mathematics bypass individual moves?

| ID | Attempt and result | Evidence and next step |
|---|---|---|
| P1 | **Lean.** Represent games by families closed under allowed smaller trees. Count the available moves and constrain how a new rank can be added. | [Schedule](TreeThree/Profile.lean), [insertion](TreeThree/Insertion.lean), [transition](TreeThree/Transition.lean). Seek a compact description of reachable families. |
| P2 | **Draft.** A profile recurrence skips stretches with no choices. Arbitrary families of the same size need not have equally good extensions. | [Profile argument](ProfileResearch.md). Test any proposed compression on reachable families before attempting a general proof. |
| P3 | **Lean for pairs, draft for triples.** A unary stem plus sorted arms leads to a constrained tuple game. | [Pairs](TreeThree/SortedPairs.lean), [triples](SortedPair.md), [alternative interleaving](SortedPairGap.md). Resolve the sorted triple case before applying it to larger binary classes. |
| P4 | **Draft.** Count vertices with two nonleaf children. A prescribed prefix can prevent the desired exchange. | [BranchSplit](BranchSplit.md). The example leaves open an exchange from the empty history. |
| P5 | **Draft.** Scheduling theory solves the order of a fixed set. Mixing different sets of the same size can satisfy every scheduling test on average even when no single feasible set exists. | [Averaged profiles](ResearchProfiles.md#2-averaging-exact-profiles-has-an-unbounded-gap). A better relaxation must carry information across turns. |
| P6 | **Draft and test.** Count the ways to add a leaf or insert a unary vertex, then prune. Reversing the two operations leaves a multiple of the original tree. This gives a weighted restriction on missing neighbours. | [Growth identity](ResearchProfiles.md#5-a-growth-identity-with-unary-splicing), [finite checks](tools/profile_experiment.py). Try summing the inequalities along a reachable sequence of ranks. |
| P7 | **Draft and test.** A tree automaton counts how many moves can be played safely before a genuine choice arises. A finite signature records which forbidden patterns can occur. | [Counting method](ResearchAutomata.md), [experiment](tools/automata_experiment.py). The automaton changes with the prohibitions. Look for a way to compare the next two states without reconstructing either in full. |
| P8 | **Lean for a restricted continuation.** A 361-move D prefix permits a game with an exact 196-digit shift followed by the terminal-zero game. The entire residual may contain more choices. | [Kernel count](TreeThree/CapacityJump.lean), [reachable lower bound](TreeThree/CapacityPrefix.lean), [distinction from experimental prefix](ResearchAutomata.md#what-lean-has-certified). Try to force such a region in an optimal play. |
| P9 | **Draft and test.** For D compare equal numbers of zeros using their branching skeletons. For unequal counts first project to a subset of target zeros. A single deletion at a time is enough for testing closure. | [Skeleton argument](DSkeleton.md), [finite checks](tools/d_skeleton.py). Test the projection on a fixed skeleton in Lean, then look for a recurrence for its decorations. |
| P10 | **Draft and test.** In the two families from O9 the downward neighbour counts agree at every adjacent pair of sizes. The difference of upward counts is given by counts of vertex orbits. It is unbounded in both directions. | [Proof on paper](Payload.md), [direct comparisons](tools/d_payload.py) on 849,805 pairs per family through size eight. Try controlling unions of excluded sets across several sizes, since single-source degrees ignore overlaps. |

## Failed shortcuts worth remembering

| Attempt | What went wrong | What would justify trying again |
|---|---|---|
| Compare the two O9 candidates by a uniform size-nonincreasing map | In each direction, reflection and equal counts would force an isomorphism of the size-five to size-six graphs. Both have 418 edges, but the degrees differ. [Obstruction](AfterD.md#why-the-remaining-pair-needs-a-different-idea) | Allow a preliminary sequence, condition on a later move, or transform entire schedules together. |
| Treat every blue vertex in D as an opaque label | A spare zero can be skipped to match a green side branch. The tree $1(0,1)$ enters $1(0,01)$. [Example](DSkeleton.md) | Require equal zero counts or delete unused zeros and reconnect their green children. |
| Always eliminate the fewest next moves | [Seven choices after a fixed prefix](ResearchProfiles.md#4-losing-the-fewest-immediate-extensions-can-be-suboptimal) in the one-colour game capped at size 12. The unique smallest loss leads to 74 moves, while two other choices reach 75. | Track which trees survive. The uncapped game remains open. |
| Use one missing five-vertex pattern to pay for all later copies | Playing it immediately also forbids its extensions. [Five cases](ResearchChains.md#a-partial-observation-about-simpler-chains) lack an adequate budget argument. | Supply a legal sequence of preliminary moves and check the very first block before relying on growth later. |
| Recolour descendants of zeros in A to get F | A unary insertion shifts a branching vertex. The recoloured comparison loses the original meet. [Example](WOpening.md#why-simple-recolouring-is-insufficient) | Retain the branching point with a forced marker, as in O4. |
| Replay a grouped branch without checking its attachment | A match deeper in the target can change its meet with another branch. [Proposed repair](WCompare.md) | Prove attachment or concrete meet equalities for every cross-branch pair. |
| Use the original six-marker schedule | An early tree could enter a later block. [Log, checkpoint 8](PROGRESS.md#verified-checkpoint-8--improvement-over-a-published-comparison) | Check all earlier blocks against later ones. [GoucherStart](TreeThree/GoucherStart.lean) uses a corrected schedule. |
| Sort all shadow minimizers into one nested order | In the [small family example](ProfileResearch.md), minimizing families of sizes four and nine cannot be nested. | Restrict to families actually reached in play, or retain extra information about shape. |
| Apply ordinary lexicographic compression to sorted arms | Two points have six upper neighbours under the proposed order, while another choice has five. [Example](SortedPair.md#6-why-simple-grading-is-insufficient) | Use the geometry of the sorted rows, including the slack coordinate. |
| Forbid a multiset of sides using a single marker | The two zero sides of a fork cannot use the same target arm. That arm may still contain the whole fork. [Counterexample](Layered.md#a-failed-stronger-exchange-and-the-remaining-question) | Preserve distinct match positions or restrict the exchange to a single side. |
| Treat a bound or exact identity as an evaluation | A maximum can remain inside a formula. The finite product and terminating search exceed feasible direct computation. [Product](Product.md) | Prove a matching construction and upper bound, or eliminate the unknown by a computable structural rule that genuinely evaluates it. |

## Reading by problem

These are selected starting points. The project has no comprehensive priority survey.

| Topic | Source and relevance |
|---|---|
| Which function? | [Friedman](https://fomarchive.ugent.be/2006-March/010279.html) gives the coloured convention. [Giroux](https://arxiv.org/abs/2601.19658) analyzes the unlabelled weak function. Keep their budgets and arguments separate when comparing L2–L6. |
| Exact arithmetic | [Barstein](https://hexagonmath.org/2612.03285v1) derives the tower identity and identifies an unknown height. The [imported proof](src/TREEn.lean) supplies the starting point for E1. |
| Controlled sequences | [Figueira, Figueira, Schmitz and Schnoebelen](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/FFSS-lics11.pdf) bound bad sequences of tuples. [Schmitz and Schnoebelen](https://www.lsv.fr/Publis/PAPERS/PDF/SS-icalp11.pdf) study sequences of words. For E2 and U1, check the norm and the budget spent by each part. |
| Termination and residuals | [Goubault-Larrecq](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/JGL-mfcs13.pdf) uses recursive expressions and path orders for a topological form of Kruskal. [The upper-bound note](Joint.md#context-from-other-fields) gives further references for U1–U3. A terminating recursion can still overestimate the game. |
| Optimization and counting | [Profiles](ResearchProfiles.md) connects P1–P6 to scheduling, polyhedra and growth operators. [Automata](ResearchAutomata.md) gives sources for P7–P8 on pattern recognition and counting unordered rooted trees. |
| Benchmarks | [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3), [Goucher](Goucher.md), [Deedlit comparison](Spines.md). No ordering against every proposed bound is established. |

## Reproducing the evidence

Run `./verify.sh` from the checkout for [the Lean results and small regression tests](verification.txt). The additional [research checks](tools/check_research.py) run with `python3 -B tools/check_research.py` on Python 3.10 or newer. They check the route IDs and local links and rerun the seven exploratory programs. A successful experiment has the limited scope specified in its note.

**Verification detail.** Testing all possible maps for the table of 14 possible fourth moves was slow and memory intensive. The current [table checker](TreeThree/Fourth.lean) first suggests one suitable map for each enumerated tree and then verifies it in the Lean kernel. A bad suggestion fails verification. The earlier exhaustive version reached the same conclusion. Both runs used the same tree model.

## Updating this index

Keep the IDs stable. For a new attempt, write down the claim, the exact class and starting budget, the evidence, what failed or succeeded and what would change the conclusion. Link the smallest reproducible example when a shortcut fails. If a draft becomes a Lean theorem, record any change in assumptions. Add the dated or numbered milestone to [PROGRESS.md](PROGRESS.md) and keep earlier failures here so the same idea is easy to recognize under a different name.
