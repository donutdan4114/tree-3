# TREE(3) · Verified results and the remaining problem

**Uppercase TREE(3) remains unknown. Lowercase tree(3) is exactly 844,424,930,131,960.** See the [five-page note](paper/weak-tree.pdf) and [focused theorem statements](CheckWeak.lean). Lean verifies exactly two optimal openings through turn twelve, strictly tighter bounds on both sides, the exact comb endpoint, and a product identity. The product encodes a search that has not been evaluated at the full horizon. Priority relative to earlier work is unresolved.

[NestClock.interval and separation](comparison/NestClock.lean) give the [current interval](NestBound.md). One new phase covers the previous reserve from [VectorClock](comparison/VectorClock.lean). Both lower estimates improve. The [smaller upper endpoint](Shift.md) from [ShiftClock](comparison/ShiftClock.lean) is unchanged.

[Fresh.interval and separation](comparison/Fresh.lean) improve the two rounded endpoints from [Refined](Refinement.md). [The previous guide](Fresh.md) gives the exact inequalities and limitations. [Earlier proofs of lowercase tree(3)](PRIOR_ART.md#other-formalizations) include Dstty's complete November Lean proof. [Address.upper](address/Bridge.lean) verifies the weak premise used by another project. Its uppercase bounds use different growth conventions.

[Fusion.interval](comparison/Fusion.lean) improves both ends of [Linked.interval](comparison/Linked.lean), which combined two earlier approaches. [Direct.manuscript](comparison/Direct.lean) and [Sharper.comparison](comparison/Sharper.lean) compare directly with the 20 December manuscript. [Prior work and possible reviewers](PRIOR_ART.md) identifies antecedents and open priority questions.

## What is known about the three-branch block?

[The first three costs](TreeThree/SecondThird.lean) are exactly $t,t+1,t+2$, where $t=844424930131967$. [Two-move recovery](Second.md) and [at most ten tests](Probes.md) give recognition criteria. A [three-test argument](ThreeTests.md) is still at paper level. The [three-star theorem](StarOpening.md) determines the first shape independently of these criteria. If the allowance stops at $t+1$, [OpeningSix.ceilingActual](TreeThree/OpeningSixCap.lean) gives the number of eligible shapes through the cap minus six. [SecondCap.optimalPair](TreeThree/SecondCap.lean) reduces the case of $t+2$ to minimizing omissions. The [proposed count](Shadow.md) and [larger cap](Lookahead.md) need further review. These results leave the global lower and upper endpoints unchanged.

[BinaryDelay.atStart](TreeThree/BinaryDelay.lean) forces every eligible all-binary triple of cost less than a tower of 844,424,930,131,937 twos in every optimum of Three at its actual start. The [delay argument](BinaryDelay.md) rules out such a first move. [OneArm.actual](TreeThree/OneArm.lean) extends this to **one** binary arm and includes the endpoint.

[PairStart.split and factor](TreeThree/PairStartSplit.lean) prove the strict-pair division at **every** initial pair budget from $2b+2$ in the actual middle class, including the smallest input of the [five-row formula](FivePair.md). [PairStart.sharp](TreeThree/PairStartSharp.lean) forces the opposite order somewhere in every optimum one unit below. [OneSpare.supply](TreeThree/OneSpare.lean) gives a separate lower witness for the constrained single-tree game. See [the threshold proof](PairThreshold.md).

[LeastUpper.split](TreeThree/LeastOffer.lean) separates all larger uppers from the least one for downward closed intervals above a minimum of size $h\le b+3$ under the [cover and budget assumptions](OneCover.md#the-general-division-above-a-least-upper). [OneCover.opening](TreeThree/OneCoverOpen.lean) needs only one cover at $h+2b+1$ when $h\le6b-1$, without closure. This forces a cover and two minimum middle trees. When all covers embed into every nonminimum upper, [one pair row remains](TreeThree/OneCoverRow.lean). [OneCover.twoRows](TreeThree/OneCoverTwo.lean) verifies two successive rows at excess two under the corresponding two-level assumptions. No evaluation of the pair maxima follows.

[UpperSteps.uppercase](TreeThree/UpperStepsBridge.lean) verifies four successive triples in a common frame. Turn 844424930131975 is $U^2E,Y,Y$ and uses its whole allowance. [UpperSteps.stages](TreeThree/UpperStepsFourth.lean) leaves a separately optimal game with every upper receiving $UE$ and missing $U^2E,Y,Z$, followed by the pair row with $E$ fixed and the unmarked remainder. [Why the alternative loses a turn](FourthStar.md).

[SideSteps.uppercase](TreeThree/SideStepsBridge.lean) adds turn 844424930131976. [Three complete fixed rows](FifthStar.md) are now separated. [SideSteps.length](TreeThree/SideStepsLength.lean) gives the exact dependence of their budgets on the remaining single-side length and on preceding rows. [SingleSide.split](TreeThree/SingleSideSplit.lean) resolves the single-side game into two individual turns and the first two rows.

[SingleSide.uppercase](TreeThree/SingleSideBridge.lean) gives the two possible patterns through turn 844424930131978 of every optimum. [Both are attained](TreeThree/SingleSideAttain.lean) in unrestricted Three. [SingleSide.rows](TreeThree/SingleSideRows.lean) gives the five consecutive rows in every longest Three play. With $a(r)$ the middle pair maximum at $2b+r$ and $F(r)=r+1+a(r)$, [FivePair.product](TreeThree/FivePairProduct.lean) gives exactly $F^5(2)-2$ for the product at $t+2$. [FivePair.stages](TreeThree/FivePairLength.lean) places the start of the unmarked game at $t+F^5(2)$. The [pair lengths](FivePair.md) and the unmarked length remain unknown.

At $r=2$, [StrictSeeds.opening](TreeThree/StrictSeedsStart.lean) and [StrictSeeds.unique, count and occurs](TreeThree/StrictSeedsTen.lean) give exactly ten strict pairs fitting the first allowance, and all ten occur somewhere in every longest play. [StrictSeeds.recognize](TreeThree/StrictSeedsProbe.lean) tests whether two double elongations start the game by absence of one pair at the next allowance. [Inside.first and omitted](TreeThree/InsideFirst.lean) force this opener and prove universal absence of the test pair.

At $2b+3$ let $g$ be the longest strict continuation where at least one tree in each pair misses the double elongation. In terms of the single middle-tree maximum $u$ at the actual vertex allowance, [Inside.length](TreeThree/InsideLength.lean) gives $a(2)=1+g+u(b+3+g)$. [Inside.uppercase](TreeThree/InsideBridge.lean) forces turn 844424930131979 in every longest TREE(3) play given the two preceding moves. See [the exchange proof](InsideOpening.md).

[AfterSpike.firstTwo and length](TreeThree/AfterSpikeForced.lean) force the second pair and give $a(2)=2+h+u(b+4+h)$, where $h$ is the maximum of the [exact remaining domain](AfterSpike.md#the-exact-residual) from $2b+4$. [AfterSpike.allNine](TreeThree/AfterSpikeBridge.lean) identifies the first nine triples in a single frame through turn 844424930131980. The sixth and seventh moves determine both of the next two. The remaining maxima are open. The global estimates are unchanged.

[AfterSpike.cutAt](TreeThree/DelayCut.lean) forces full-cost first occurrences and the order of an entire family of components. [The delay](Delay.md) forces $(M_0,M_0)$ third. The fourth pair has $B$ and a free arm of size $b+4$. [AfterSpike.delayLength](TreeThree/DelayMain.lean) gives $a(2)=3+g+u(b+5+g)$ with $g$ the remaining maximum from $2b+5$ on pairs with at least one free arm. [AfterSpike.allEleven](TreeThree/DelayBridge.lean) keeps the same side choice through turn 844424930131982. The identity of the free arm and the length $g$ remain unknown.

[AfterSpike.sevenStart](TreeThree/SectorMain.lean) extends the strict opening by $(M_0,A),(B,T),(A,A)$, with $A$ the fourth partner and $T$ free of size $b+6$ missing $A$. [AfterSpike.whole](TreeThree/SectorOpen.lean) forces the high game entirely before the low one for every compatible choice after six pairs. With $m$ the best linked total across those choices, [AfterSpike.sectorLength](TreeThree/SectorLength.lean) gives $a(2)=6+m+u(b+8+m)$. [AfterSpike.allFourteen](TreeThree/SectorBridge.lean) locates fourteen moves in the original optimum. [The two regional lengths](Sector.md#the-length-reduction) still require evaluation.

[AfterSpike.eightStart](TreeThree/TerminalBridgeMain.lean) forces $(M_0,W)$ next. The new arm extends $T$ by a vertex while still missing $B,M_0,A$. [AfterSpike.allFifteen](TreeThree/TerminalBridge.lean) makes the transfer through turn 844,424,930,131,986. For each compatible choice [AfterSpike.terminalLength](TreeThree/TerminalLength.lean) reduces the upper game to one pair, a longest prefix without a component equal to $T$, and a nonempty longest one-tree game. The [two lengths](Terminal.md#length-identity) remain unknown.

[InsideNext.price](TreeThree/InsideNext.lean) gives costs $b+1,b+2$ for the first remaining strict pair. [InsideDepth.enough](TreeThree/InsideDepth.lean) proves $p(r)\ge3+2^{1000t}$ at every $r\ge2$. Consequently [InsideDepth.uppercase and inAll](TreeThree/InsideFiveBridge.lean) force all middle shapes of size at most $b+5+2^{1000t}$ beside $Y$ in each of the five settings. This includes all choices of three-vertex bottom trees under $i+1$ complete levels of degree $d=b-2$ for $0\le i\le20t$. The [multiset count](InsideFive.md) is a separate paper argument with finite checks.

[FanCut.exactSingle and exactPair](TreeThree/FanFinal.lean) split the single part of every actual pair row into $d=b-2$ level maxima. Starting at $s_d=b+r+p(r)$, set $s_{i-1}=s_i+P(s_i,H_i)$ down to one, where $H_i$ means that the maximum number of nonleaf children at a degree-$d$ site is $i$. Then $a(r)=p(r)+s_0-s_d$ for all $r\ge2$. [FanCut.mandatory](TreeThree/FanOrder.lean) proves every optimum follows this order for any $d\ge7$ and $s_d\ge1000d$. [FanCut.uppercase](TreeThree/FanRows.lean) locates the five ordered segments in every original optimum. See [the proof and open lengths](FanCut.md).

[MiddleCut.parts and length](TreeThree/MiddleLength.lean) identify three successive optima [inside the product](MiddlePairs.md). First the upper arm strictly exceeds $E$. Then $E$ is fixed and both middle arms strictly exceed $Y$. Finally $E,Y$ are fixed and the third arm runs through [a one-tree game](TreeThree/MiddleSingle.lean). [MiddleCut.forced](TreeThree/MiddleFree.lean) gives compulsory membership of eligible predecessors of $EMN$ with $M,N$ both missing $E$, up to cost $t+2+2^{1000t}$, without separate caps on the two targets. This includes cases where neither middle target is $Y$.

[MarkedCut.stages and length](TreeThree/MarkedLength.lean) prove that in the actual uncapped Three game, every longest play after the first two moves consists of [two separately optimal games](MarkedBlock.md). The first is a product with a distinguished arm and an unordered pair by [MarkedCut.order](TreeThree/MarkedProduct.lean). It ends with $EYY$. With respective lengths $M,N$ the second starts at $t+2+M$ and the full block has length $2+M+N$. Neither length has been evaluated.

[StarOpening.uppercase](TreeThree/StarFinal.lean) gives the shape of the tree on turn 844,424,930,131,972 of every longest three-colour game up to the indicated colour choices and four-vertex branch. Its three stars have $2^{48},2^{48},2^{48}-1$ vertices. [StarBridge.block](TreeThree/StarBridge.lean) relates the entire optimal Three list to the original history in order. [StarHigh.high and forced](TreeThree/StarHigh.lean) give an individual degree constraint on the first $t$ moves and a compulsory class through $2t$. [StarOpening.actual](TreeThree/StarOpening.lean) characterizes the entire layer at $t+1$ with exactly six omissions, with no cap. [StarList.uppercase](TreeThree/StarListFinal.lean) gives a single choice of frame for this turn and the next. On turn 844,424,930,131,973 the three varying arms have [one of six shapes](CubeDelay.md#six-possibilities-for-turn-844424930131973) by [SixList.uppercase](TreeThree/SixList.lean). A [finite calculation](AfterStars.md#counting-and-identifying-the-short-list) distinguishes these shapes by the number of omissions at $t+2$. [SixTests.recover and same](TreeThree/SixTests.lean) show how to read the second shape from [three fixed questions](AfterStars.md#three-fixed-questions-on-six-rows) about omissions in the uncapped Three block. [TwoRows.uppercase and answers](TreeThree/TwoRows.lean) narrow the choice to [two triples and one question](TwoRows.md). [Slot.noMinimum](TreeThree/SlotMinimum.lean) also excludes a return of the minimum arm for the rest of the first $2^{999t}$ moves. [JointForce.second and answers](TreeThree/JointSecond.lean) force three elongated stars and settle all three questions. [JointForce.uppercase](TreeThree/JointBridge.lean) also gives [two possibilities](Elongated.md) for turn 844,424,930,131,974 in the same frame. [DoubleStar.uppercase](TreeThree/DoubleStarBridge.lean) forces the larger plain star. [DoubleStar.layerTwo and layerThree](TreeThree/DoubleStarLayer.lean) fix membership on both layers. The [counts](ThirdStar.md#what-happens-at-the-next-three-sizes) remain separate. [JointForce.forced](TreeThree/JointThird.lean) proves the delayed family for every $E$-avoider of size at most $2^{590}$.

[StarDelay.target](TreeThree/StarDelay.lean) forces all triples of two copies of the smaller star and any eligible third arm through total cost $t+2^{999t}$. [MiddleDelay.forced](TreeThree/MiddleDelay.lean) forces a second family through total cost $2t$. The two delay arguments apply in every optimal Three play at the actual input. They give no change to the global bounds.

## Which opening wins?

[Forced.three](TreeThree/Forced.lean) proves that every optimum starts with a singleton, a same-colour edge in a second colour, and a fork whose root has the second colour and whose two leaves have the third. [The fourth move](Forced.md) is either a path or a fork with a single edge above it. [Blocks.all](TreeThree/Blocks.lean) forces an uninterrupted final colour block in every optimum for every alphabet with at least three colours.

[Fifth.three](TreeThree/FifthFull.lean) forces the next tree given the fourth. [Fifth.tie](TreeThree/FifthClocks.lean) proves that a tie in the restricted game is equivalent to a tie in the unrestricted game. The [delay theorem](Fifth.md) limits the first possible turn for each other four-vertex alternative. [Seventh.three](TreeThree/Seventh.lean) forces the sixth and seventh moves as well. The [opening guide](Seven.md) explains both strict comparisons. [EightFinal.three and tree](TreeThree/EightFinal.lean) fix the eighth tree in each row. [Nine.three](TreeThree/Ninth.lean) forces the ninth tree, a green root with two copies of the unused pattern. [Twin.realized](TreeThree/TwinFinal.lean) proves **both rows attain TREE(3)**. The [opening guide](Nine.md) explains the strict losses, the tie, and the first decomposition into three lengths. [TenOpening.optimal](TreeThree/TenFinal.lean) forces the tenth move, one copy of the unused pattern and five green leaves below a green root. [Eleven.optimal](TreeThree/ElevenFinal.lean) forces the eleventh tree and then a block with one varying branch. [Twelve.optimal](TreeThree/Twelve.lean) forces the first varying tree to be a three-leaf star. See [the nonstar comparison](Twelve.md) for the Lean proof and [the matching upper bound](WeakOpening.md) for the star branch. [WeakExact.value](TreeThree/WeakExact.lean) gives the exact length of the block. [WeakBlock.jump](TreeThree/WeakBlock.lean) proves that in every optimum turn 844,424,930,131,971 uses nine vertices and its successor uses all 844,424,930,131,972. The [forest reduction](Eleven.md#what-remains-to-evaluate) splits that block from the triples. [Changing the starting allowance by one](OpeningShift.md) suffices to compare the two games in either direction. [ShiftBounds.jump](TreeThree/ShiftBounds.lean) quantifies the effect relative to TREE(3).

## Which turns are fixed?

[Phases](Phases.md) proves that every optimum has the same phase boundaries and ends with exactly $(N+1)/2$ single-colour paths of consecutive decreasing sizes. [PhaseBounds](PhaseBounds.md) gives lower and upper estimates for the three unknown starting turns $W,v,u$. The upper estimates for $W$ and $v$ lie strictly below the inherited ceiling for $u$. [FourInterval](TreeThree/FourInterval.lean) adds a new ceiling from turn 6. The [first refinement](Interval.md) gives strictly better bounds on both sides of all three phase starts relative to that estimate. The [one-fork classification](TwoCoordinates.md) gives exactly two possible histories for the last $3(N+1)/4$ trees at fixed final colour.

After the one-colour game the triples have [six compulsory blocks](Fusion.md#six-compulsory-blocks). [TrioMore.sizes](TreeThree/TrioMoreFinal.lean) proves that their final trees have 14, 13, 11, 12, 10 and 8 vertices in that order. The next turn after each uses all available vertices. The [recurrence](TreeThree/TrioMoreNatural.lean) still requires two restricted maxima and values of the weak function.

[TagExact.actual](TreeThree/TagExactFinal.lean) determines the rest of the first unresolved block from one finite count and the existence of a live move at the allowance once $M<3p+1688849860263914$. A [test on an intermediate size](Counting.md) can be used even if the maximum $M$ is unknown. This sharpens the [earlier thresholds](Refinement.md#what-remains-after-the-one-colour-block). The parity shortcut fails for some [legal prefixes](Counting.md#why-the-parity-assumption-matters).

[TagPeak.probes](TreeThree/TagPeakFirst.lean) characterizes a proposed opening of Pair or Three by the absence of two specific extensions in a longest play. The set of shapes at the next cost also determines that opening. The [three-star theorem](StarOpening.md) now fixes this first layer.

## Latest lower estimate

[VectorClock.interval and separation](comparison/VectorClock.lean) raise the lower bound again, retaining the same upper bound. [VectorPlay.actual](TreeThree/VectorPlay.lean) checks the variable number of counters and [VectorWidth](TreeThree/VectorWidth.lean) checks that the first phase covers the previous reserve. [The remaining 281,474,976,710,642 phases](GraftVectors.md#the-verified-comparison) precede the original rows.

[GraftClock.interval and separation](comparison/GraftClock.lean) improve the lower endpoint from Prefix and retain the upper endpoint. [Resetting the number of added leaves](Graft.md) allows an entire Pair game at each count. The two earlier calls of the new growth function needed to cover the old reserve leave $w(281474976710652)-3$ further calls. The weak-tail alphabet in [Several counters](GraftVectors.md) is still a draft.

[Prefix.interval and separation](comparison/Prefix.lean) improve the full lower endpoint from Fresh while retaining its upper bound. The [preliminary play](Prefix.md) fits a second complete weak game at offset three into a construction for the first unresolved block. Its initial triple saturates the budget. No assertion that it is an optimal triple follows.

[Fresh.full](comparison/Fresh.lean) beats $F_{\omega^3+1}(Z)$, including the extra $\lfloor(\log_2 Z)/4\rfloor$ repetitions of $F_{\omega^3}$ beyond the first $Z$. The [four-child clock](comparison/CubeBuild.lean) uses the previous starting allowance. A [guard from the first weak tree](TreeThree/GuardTriplePlay.lean) fits the initial triple budget with one vertex left. [GuardWidth](TreeThree/GuardWidth.lean) carries this through two more Pair games. [The final comparison](Fresh.md#computing-the-lower-endpoint) measures the improvement after rounding.

### Preceding estimates

For $Z$ the entire lower estimate in [the December manuscript](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=2), [Direct.extra](comparison/Direct.lean) proves that $Z+\lfloor(\log_2 Z)/4\rfloor$ applications of $F_{\omega+\omega}$ starting at $Z$ still give a value strictly below the earlier Fusion endpoint. [The proof](Fusion.md) uses a clock with a variable number of digits and counts changes in both the counter and the stack. [PhaseBudget.comparison](TreeThree/PhaseBudget.lean) separately improves the local guarantee without the external dependency.

[Repeated.comparison](TreeThree/Repeated.lean) starts at the entire lower bound from PureFinal. Repeat the operation $x\mapsto x+R_{4+x}(x)$ at least as many times as a tower of 65,538 twos. The [new guarantee](Repeated.md) is larger still. [Repeated.arithmetic](TreeThree/Repeated.lean) gives a separate version with arithmetic endpoints.

[PureFinal.fixed](TreeThree/PureFinal.lean) starts with the full lower endpoint $L$ from the nested construction below. [A green side game](Pure.md) gives a new lower bound strictly above $L+R_{2^{999}+4}(L)$, with $R_0$ the tower rule. The [preceding combined interval](TreeThree/TwinInterval.lean) retained this lower bound and reduced the upper endpoint.

[Nested replays](Hyper.md) increase the depth with the size of the seed. Start with a function that builds a tower of one more two than its input. Four times, replace the function by a rule that applies it to the input as many times as the value of that input. [HyperFinal.interval](TreeThree/HyperFinal.lean) proves that applying the resulting rule to the previous projected lower endpoint still falls strictly below the new guarantee. [HyperBound.lowerAt](TreeThree/HyperBound.lean) also proves a family of direct bounds for every depth up to the seed.

The earlier [second diagonal](DiagonalNext.md) reuses the first hierarchy at a variable level. [ScoreGrowth.lower](TreeThree/ScoreGrowth.lean) quantifies the increase in the final score. Take the entire previous projected lower bound as the argument and number of iterations of the tower function. The resulting number is smaller than the new lower endpoint.

[BoostNext](BoostNext.md) proves that the previous SafeBoost guarantee $P$ can be used as a level, iteration count and argument simultaneously, with $J_P^{[P]}(P)$ still below the new result. [BoostWindow.strictScore](TreeThree/BoostWindow.lean) proves a strict increase even after projection through the endgame.

[SafeBoost](SafeBoost.md) buys enough starting allowance for at least $2^P$ replays, where $P$ is the entire [HighFan](HighFan.md) guarantee. [SafeBoost.growth](TreeThree/SafeBoost.lean) strictly beats the later [452,101,820-replay bound](Safe.md) including its ending. [PhaseBounds.bounds](TreeThree/PhaseBounds.lean) keeps this estimate and the preceding projected floor. The same construction works after either fourth move. [A strict comparison](T5.md) was one ingredient of the full fifth-move theorem.

## Earlier estimates

[FanGuard.distance](TreeThree/FanGuard.lean) uses the entire preceding Guard lower bound $P$ as both the starting height and the iteration count for a tower of twos. Its result still falls short of the new [variable-width construction](FanGuard.md). [FanWindow.bounds](TreeThree/FanWindow.lean) retains the earlier lower endpoints.

[AfterBand.distance](TreeThree/AfterBand.lean) beats the full [BandTail bound](Ranks.md) even after using that earlier guarantee as both the starting value and the number of iterations of a tower of twos. [Guard.distance](TreeThree/Guard.lean) improves the result again. [GuardWindow.bounds](TreeThree/GuardWindow.lean) combines the [guard construction](Guard.md) with the endgame calculation.

## Repeated diagonal iteration

[Spine.comparison](TreeThree/SpineBound.lean) proves that the first diagonal step in the [new construction](Spines.md) exceeds both the entire two-depth bound below and the expression in [Deedlit's 2013 answer](https://math.stackexchange.com/a/320162). Decreasing the long-arm count lets the new construction apply that step repeatedly. For $B$ the larger of these benchmarks, [Spine.factor and Spine.gap](TreeThree/SpineGap.lean) show that the new guarantee exceeds both $B\cdot2^B$ and the result of applying the tower-of-twos operation $B$ times starting from $B$. The [six-page manuscript](paper/spines.pdf) includes the proof and review status.

## A comparison with Goucher's lower bound

Let $w(x)$ be the maximum length in the one-colour game allowing $x+i$ vertices on move $i$, starting at 1. Let $g^{[j]}$ mean $j$ iterations, and set $f(m)=w^{[m]}(7)$. [Goucher’s Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) uses five iterations of $f$. [Goucher.comparison](TreeThree/Goucher.lean) proves

$$
\boxed{f^{[5]}(8)<f^{[\,f(f(8))+1\,]}(8)<\mathrm{TREE}(3).}
$$

[The proof](Goucher.md) first plays two-colour trees with all blue vertices at depth two. It then moves all blue vertices to depth one. Earlier trees cannot embed in the latter trees, so the same branch counts can be used again with a much larger budget. The comparison uses the weak tree function. A separate bound below uses arithmetic recurrences only.

### Spending the extra turn

Let $R=f(f(9)+10)$ and $S=f^{[R+3]}(8)$. [Surplus.comparison](TreeThree/Surplus.lean) strengthens this result to

$$
 f^{[\,f(f(8))+1\,]}(8)<S<S+20+w(S+20)\le \mathrm{TREE}(3).
$$

The [research note](paper/markers.pdf) shows how one extra short branch changes the next budget. Switching from depth two to depth one then permits $R+3$ passes. The last term in the bound comes from the all-green sequence that can still follow. We have not shown this schedule is optimal.

## Uniform upper comparison

[Iteration.uniform and fixed](comparison/Iteration.lean) compare the new upper endpoint to the entire family in §21 of the 20 December manuscript. Each of four successive operations replaces a function $h$ by $x\mapsto h^{[x]}(x)$. Even the fourth rule built from the endgame score and applied to the new upper bound still falls below every estimate in the family. [Detailed comparison](Fresh.md#comparison-with-the-december-family).

The [comparison of growth conventions](Normalize.md) is verified through $\omega^2$ and its finite successors. The further extension up to $\omega^\omega$ remains a draft. The full ordinal intervals are still unranked.

## Arithmetic upper bounds

[TaxLeap](TreeThree/TaxLeap.lean) and [TaxLeap.Diagonal](TreeThree/TaxLeapFinal.lean) give successive improvements of the symbolic and arithmetic ceilings. [The guide](Fresh.md#two-smaller-estimates-from-the-local-games) explains the two different choices of depth.

[DoubleTax.arithmetic](TreeThree/DoubleTax.lean) lowers the previous arithmetic ceiling, and [DoubleTax.repeated](TreeThree/DoubleTax.lean) proves that even applying the previous cost rule $A$ times to the new symbolic ceiling $A$ stays within the old symbolic ceiling. The [combined upper bound](Fusion.md#lowering-both-ceilings) also uses a smaller ordinal index than the December manuscript's main upper estimate.

The [repeated inversion](Repeated.md#the-upper-calculation) replaces the single inversion below. The symbolic count uses a one-colour maximum. The arithmetic version uses $4K+20$ inversions with $K$ a tower of 65,538 twos. Both improve the following ceiling.

[UpperGhost.rounding and roundedJump](TreeThree/UpperGhost.lean) give the [single-shift upper estimate](Ceiling.md). Let $M$ be the four-label ceiling for the binary start. The whole game now satisfies $\mathrm{TREE}(3)+6\le M$. Round $M-6$ down to an endgame score. After $\lfloor M/8\rfloor$ iterations of the diagonal tower operation this rounded ceiling is still below its predecessor.

The [spare turn](ExtraCap.md) is available under four different estimates. The [preceding upper calculation](Inversion.md) uses it to insert seven trees and then a binary game with initial allowance eight. [CapFinal.interval](TreeThree/CapFinal.lean) compares the new ceiling with the two previous ones.

[PayloadBound.cap](TreeThree/PayloadBound.lean) uses the same integer label for the two candidates on turn 4. It records the number of green vertices under a blue vertex. Within each family an embedding of codes lifts to a tree embedding. [This intermediate interval](TreeThree/PayloadBound.lean) uses the minimum of this upper estimate and the earlier one. That step alone does not establish strictness.

[OpeningOne.bounds](TreeThree/OpeningOne.lean) uses the known opening to eliminate the path option in the [upper calculation](Joint.md#one-branch-after-the-optimal-opening). The new rule is exact on finite sums and products of singleton and empty codes. The projected TREE(3) ceiling is no larger than before. This earlier calculation leaves strictness open.

[Horizon.upper](TreeThree/Horizon.lean) proves $\mathrm{TREE}(3)\le\min(B(P_3,1),B(D,3))-1$. The [full arithmetic definitions](UpperVerified.md) do not use a tree-game maximum. The first estimate starts from the three-colour game. The second exploits the exclusion created on turn 2. [The product identity](Product.md) uses the smaller bound to give an unconditional finite expression. Its expansion still counts whole plays.

## What can now be evaluated

Use Friedman's labelled trees with unordered siblings and root movement. A comparison is a colour-preserving injection that preserves binary meets. Turn $i$ permits up to $i$ vertices. A tree played earlier cannot embed into a tree played later.

Write $b_0=2$ and $b_{i+1}=2^{b_i}$. In [Barstein's preprint, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18) the tower formula for TREE(3) uses three successive endpoints $W,u,h$. After turn $W-1$ the remaining game has one colour. At $u$ only combs remain. At $h$ only combs with at most two forks remain. The preprint's identity is $\mathrm{TREE}(3)=4b_{h-3}-1$.

**Theorem.** Given $u\ge4096$, the following arithmetic calculation gives $h$ exactly. Here $A$ is the Ackermann–Péter function with $A(0,n)=n+1$, $A(m+1,0)=A(m,1)$ and $A(m+1,n+1)=A(m,A(m+1,n))$.

Start with $t=u$. For $m=\lfloor(u-1)/2\rfloor$ down through 3, replace $t$ by

$$
\begin{cases}
t+1 & t=2m+1,\\
2m+1+A(m+2,t-2m-2) & t>2m+1 .
\end{cases}
$$

Call the result $E_3(u)$. Then $h=E_3(u)$. More generally, for every such input turn, the *longest* legal sequence of one-colour combs having at least three forks has length $E_3(u)-u$. The initial fork cutoff stays fixed throughout the recursion.

The proof is in [Optimum.exactComb](TreeThree/Optimum.lean). Its main steps are as follows.

1. A comb with $m$ forks has $m+1$ runs of unary steps. At a fixed fork count, comparison is coordinatewise. Each fork uses two vertices and one further vertex is needed for the tip.
2. [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) proves the sharp length for a sequence of tuples with sum budget increasing by one on each turn. The upper proof adds a slack coordinate, uses compression and a Kruskal–Katona bound on families of subsets, and reduces the problem to decreasing sequences in lexicographic order. The matching construction uses nested loops. Compare [León Sánchez and Ovchinnikov, Proposition 2.3](https://arxiv.org/pdf/1508.07508#page=3).
3. [Interleave.bound](TreeThree/Interleave.lean) limits how much can be gained by interleaving tuples from different classes. A comparison failure supplies a deficient coordinate and its value. Removing that coordinate reduces the dimension for all subsequent visits to that class.
4. If a higher-fork tree occurs after the first $m$-fork tree and is too large to move earlier, [Exchange.postpone](TreeThree/Exchange.lean) constructs a longer play. The odd boundary requires a separate argument. Two forced zeros in higher-fork trees there reduce their dimension enough to rule out the competing opening. See [FourFork](FourFork.md) and [TopLayers](TopLayers.md).

## What the decimal digits reveal

Let $v$ be the value immediately before the $m=3$ update. Define $i=A(5,v-9)+2$. The fourth row of the Ackermann function satisfies $A(4,n)+3=b_{n+2}$. Applying this to the final update gives

$$
h-4=A(5,v-8)+3=b_i,\qquad
\mathrm{TREE}(3)=4b_{b_i+1}-1.
$$

The [earlier decimal theorem](src/TREEnDigits.lean) identifies $h-4$ as the exact number of matching trailing digits of TREE(3) and TREE(4). [Agreement.threeFour](TreeThree/Agreement.lean) therefore identifies that number as a pure tower of twos. Its index $i$ still depends on $u$.

[Agreement.hundredCommon](TreeThree/Hundred.lean) certifies that the **number of matching digits** ends in the following 100 digits.

    4422568887190225094017989855389270912121282841628624570145528696872600159853338098615075353432948736

The height $h$ ends in the same block with the last four digits changed to 8740. For comparison TREE(3) itself ends in 94460301413731794943. These are three different integers.

## Lower bound

The earlier construction first uses 253 moves in the two-colour game to reserve a second copy of a one-colour construction. In each copy, successively shorter lists of combs with a three-leaf star at the end increase the available turn. Then the construction plays the affordable fork counts in descending order. The [full arithmetic definitions](Construction.md) give two integers $H,H_2$ that use no maximization over trees. Lean verifies

$$
4b_{H-3}-1 < 4b_{H_2-3}-1 \le \mathrm{TREE}(3).
$$

The strict comparison is with this project's earlier bound. The theorem names are TreeThree.improves and TreeThree.stronger.

### The stronger bound

**Theorem.** With $H_3$ given by the [marker recursion](LowerDesign.md), Lean now proves

$$
4b_{H_2-3}-1 < 4b_{H_3-3}-1 \le \mathrm{TREE}(3).
$$

The declarations are TreeThree.improves₃ and TreeThree.stronger₃. Every ingredient in $H_3$ is given by arithmetic recursion with explicit starting values. The inequality already improves the previous estimate before the first binary move of the one-colour stage.

The key idea is to turn an entire legal history into markers. Give a tree a new root with three extra leaf children. This four-child root cannot match a binary join, so an embedding of the marker into a binary pair must land entirely in one branch. The marker forces a pair of payloads to compare separately. A previous history of length $d$ can supply $d$ different markers in order.

To see the scale, let $G_0(x)=A(\lfloor x/3\rfloor,\lfloor x/3\rfloor)$ and let $G_{d+1}(x)$ iterate $G_d$ exactly $x$ times starting at $x$. Write $S$ for the earlier arithmetic floor on $W$. Begin with $n_0=254$, $d_0=S-255$. The construction produces histories of lengths $d_i$ at turns $n_i$ satisfying

$$
n_{i+1}=6(n_i+6),\qquad d_{i+1}>G_{d_i}(n_{i+1}).
$$

[MarkerLift.growth](TreeThree/MarkerLift.lean) proves this for every $i$. After $R=\lfloor(b_{249}-12)/3\rfloor$ rounds, a final application at turn $S$ gives more than $G_{d_R}(S)$ moves. One can then play the earlier construction with its original budget or restart it with the larger budget. [MarkerBound.highFloor](TreeThree/MarkerBound.lean) verifies the stronger of these two estimates.

## What remains before the comb stage

Let $P(t,F)$ count the maximum number of moves from turn $t$ restricted to a family $F$. Write $A$ for one-colour trees with a vertex having at least three children and $B$ for binary trees that are not combs. In a tree from $B$, some vertex has two children that are both nonleaves.

[BinarySplit.exchange](TreeThree/BinarySplit.lean) proves that for every $s\ge 2^{999}$ a longest noncomb play can place **every nonbinary term first**. In particular

$$
v=W+P(W,A),\qquad u=v+P(v,B).
$$

The proof bounds the branching structure of any later nonbinary term at the first binary turn. If one is too large to move up, pruning it and replaying the suffix in binary codes gives a strictly longer history. See [the exchange argument](Noncomb.md). Both maxima still require evaluation.

There are [18 certified pairs](TreeThree/Pairs.lean) to consider for turns 2 and 3. [OpeningLift.joint](TreeThree/OpeningLift.lean) proves that **every** such pair attaining $W$ can also attain $v,u,h$ and the full length TREE(3). This lets a proof about the first colour game select an opening for all subsequent calculations. The paper arguments narrowing the 18 choices further remain outside the verified results.

## The remaining input

One can specify $u$ by a single smaller game. At turn 2 allow any red and blue tree with a blue vertex, or an all-red tree containing either a three-leaf star or a fork with two arms of length two. If $P$ is its longest legal length, then $u=2+P$. This excludes all red combs. [Front.three](TreeThree/Front.lean) provides a terminating search for $P$ and connects its result to TREE(3). The search is computationally infeasible. Evaluating $P$, or otherwise evaluating $u$, remains the central problem.

The earlier phase formulas have versions for larger alphabets. The specific D opening comparison here is for three colours. See [the research log](PROGRESS.md) and [verification transcript](verification.txt).
