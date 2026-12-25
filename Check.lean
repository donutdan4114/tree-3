import TreeThree

-- Evaluate only small cases. Reducibility is not needed for the large bounds.
#guard Search.solve 1 (fun _ : TreeResearch.Tree 1 => true) == 1
#guard Search.solve 1 (fun _ : TreeResearch.Tree 2 => true) == 3
#guard Search.solve 2 (fun _ : TreeResearch.Tree 1 => true) == 2
#guard (Alphabet.symbols 2 3).length == 82
#guard Patterns.test (Patterns.realize (CompilerMarkers.marker 3 1))
#guard Patterns.test (Patterns.realize OuterReserveObstruction.doubleEdge)
#guard Patterns.test (Patterns.realize (NativeComb.tree [true,true,true]))
#guard !(Patterns.test (Patterns.realize (NativeComb.tree [true,true])))

#check Residual.three
#check TreeThree.diagonal_lower
#check TreeThree.lower
#check TreeThree.suffix
#print axioms Search.correct
#print axioms Collapse.height
#print axioms Residual.three
#print axioms Amplify.amplified
#print axioms TreeThree.Layers.height
#print axioms TreeThree.lower
#print axioms TreeThree.diagonal_lower
#print axioms TreeThree.suffix

#check TreeThree.Optimum.exactComb
#check TreeThree.Agreement.tree
#check TreeThree.Agreement.threeFour
#check TreeThree.Agreement.hundredHeight
#print axioms GeneralLex.macaulay
#print axioms GeneralLex.tupleEndpoint
#print axioms TreeThree.Comb.layer
#print axioms TreeThree.Comb.top
#print axioms TreeThree.Comb.heightInterval
#print axioms TreeThree.Interleave.bound
#print axioms TreeThree.Exchange.postpone
#print axioms TreeThree.Optimum.odd
#print axioms TreeThree.Optimum.exactComb
#print axioms TreeThree.Optimum.height
#print axioms TreeThree.Agreement.tree
#print axioms TreeThree.Agreement.threeFour
#print axioms TreeThree.Agreement.hundredCommon
#print axioms TreeThree.Agreement.hundredHeight
#check TreeThree.stronger
#check TreeThree.improves
#print axioms TreeThree.Bootstrap.funded
#print axioms TreeThree.Bootstrap.floor
#print axioms TreeThree.heightImproves
#print axioms TreeThree.improves
#print axioms TreeThree.stronger
#guard !(Patterns.outside (Patterns.realize (NativeComb.tree [true,true,true])))
#guard Patterns.outside (Patterns.realize (CompilerMarkers.marker 3 1))
#check TreeThree.Front.three
#print axioms TreeThree.Front.reduction
#print axioms TreeThree.Front.three

#check TreeThree.Opening.front
#check TreeThree.Opening.colour
#check TreeThree.BinarySplit.exchange
#check TreeThree.BinarySplit.endpoint
#print axioms TreeThree.Pairs.cover
#print axioms TreeThree.Opening.front
#print axioms TreeThree.Opening.colour
#print axioms TreeThree.BinHits.hit
#print axioms TreeThree.BinHeight.denseStar
#print axioms TreeThree.BinBound.bound
#print axioms TreeThree.BinReplay.replay
#print axioms TreeThree.BinWarm.warm
#print axioms TreeThree.BinPay.affordableAt
#print axioms TreeThree.BinarySplit.affordable
#print axioms TreeThree.BinarySplit.unrestricted
#print axioms TreeThree.BinarySplit.exchange
#print axioms TreeThree.BinarySplit.endpoint
#check TreeThree.OpeningLift.witness
#print axioms TreeThree.OpeningLift.reduction
#print axioms TreeThree.OpeningLift.joint
#print axioms TreeThree.OpeningLift.witness

#check TreeThree.MarkerGrowth.dominates
#check TreeThree.MarkerLift.growth
#check TreeThree.MarkerBound.highFloor
#check TreeThree.improves₃
#check TreeThree.stronger₃
#print axioms TreeThree.Marker.reflect
#print axioms TreeThree.MarkerProduct.product
#print axioms TreeThree.MarkerGrowth.dominates
#print axioms TreeThree.MarkerLift.construct
#print axioms TreeThree.MarkerLift.growth
#print axioms TreeThree.MarkerLift.gainLarge
#print axioms TreeThree.MarkerLift.marked
#print axioms TreeThree.MarkerBound.highFloor
#print axioms TreeThree.MarkerBound.improves
#print axioms TreeThree.heightImproves₃
#print axioms TreeThree.improves₃
#print axioms TreeThree.stronger₃

#check TreeThree.Upper.B_upper
#print axioms TreeThree.Upper.wf
#print axioms TreeThree.Upper.R_lt
#print axioms TreeThree.Upper.B_step
#print axioms TreeThree.Upper.B_upper

#check TreeThree.Upper.descent
#check TreeThree.Horizon.upper
#check TreeThree.Horizon.packed
#print axioms TreeThree.Upper.Covers.bag
#print axioms TreeThree.Upper.Covers.tree
#print axioms TreeThree.Upper.treeChoice
#print axioms TreeThree.Upper.descent
#print axioms TreeThree.Upper.encoded
#print axioms TreeThree.Upper.upperOf
#print axioms TreeThree.Horizon.native
#print axioms TreeThree.Horizon.upper
#print axioms TreeThree.DigitProduct.extract
#print axioms TreeThree.DigitSlack.correct
#print axioms TreeThree.TurnChoices.lower
#print axioms TreeThree.TurnChoices.upper
#print axioms TreeThree.Conflicts.exact
#print axioms TreeThree.Packed.feasible
#print axioms TreeThree.Packed.formula
#print axioms TreeThree.Horizon.packed

#guard TreeThree.Packed.value 0 == 0
#guard TreeThree.Packed.value 1 == 1
#check TreeThree.Horizon.reduced
#print axioms TreeThree.Upper.twoBridge
#print axioms TreeThree.Horizon.reduced
#check TreeThree.Goucher.comparison
#print axioms TreeThree.GoucherPre.initial
#print axioms TreeThree.GoucherPre.avoidBody
#print axioms TreeThree.GoucherPre.avoidCrown
#print axioms TreeThree.GoucherReflect.bodyOrder
#print axioms TreeThree.GoucherReflect.crownOrder
#print axioms TreeThree.GoucherReflect.separated
#print axioms TreeThree.GoucherRuns.outer
#print axioms TreeThree.GoucherStart.build
#print axioms TreeThree.Goucher.strict
#print axioms TreeThree.Goucher.colour
#print axioms TreeThree.Goucher.comparison

-- End-to-end reduction and the input bound for the comb theorem.
#check TreeThree.Optimum.tree
#print axioms TreeThree.Optimum.large
#print axioms TreeThree.Optimum.tree

-- Fixed-family scheduling and the constraints on missing extensions.
#check TreeThree.Profile.schedule
#check TreeThree.ProfileTrees.transition
#print axioms TreeThree.Profile.schedule
#print axioms TreeThree.Profile.insert
#print axioms TreeThree.Profile.Maxed.downward
#print axioms TreeThree.Profile.Maxed.layer
#print axioms TreeThree.ProfileTrees.identity
#print axioms TreeThree.ProfileTrees.test
#print axioms TreeThree.ProfileTrees.reduction
#print axioms TreeThree.ProfileTrees.rigid
#print axioms TreeThree.ProfileTrees.transition

-- The sorted-pair game. The triple case remains a paper argument.
#check TreeThree.Sorted.pairLower
#check TreeThree.Sorted.pairUpper
#print axioms TreeThree.Sorted.rowsLower
#print axioms TreeThree.Sorted.rowsUpper
#print axioms TreeThree.Sorted.pairLower
#print axioms TreeThree.Sorted.pairUpper

-- Use the spare budget in both marker stages, then append the all-green game.
#check TreeThree.Surplus.comparison
#print axioms TreeThree.Surplus.strict
#print axioms TreeThree.Surplus.colour
#print axioms TreeThree.Surplus.lower
#print axioms TreeThree.Surplus.comparison

-- Variable-depth spines and repeated diagonal iteration.
#check TreeThree.Spine.realize
#check TreeThree.Spine.resets
#check TreeThree.Spine.comparison
#print TreeThree.Spine.D
#print TreeThree.Spine.H
#print TreeThree.Spine.N
#print TreeThree.Spine.rounds
#print TreeThree.Spine.count
#print axioms TreeThree.Spine.splitSlot
#print axioms TreeThree.Spine.splitAvoidBody
#print axioms TreeThree.Spine.sixLegal
#print axioms TreeThree.Spine.avoidSix
#print axioms TreeThree.Spine.avoidSixSplit
#print axioms TreeThree.Spine.avoidSplit
#print axioms TreeThree.Spine.opening
#print axioms TreeThree.Spine.seed
#print axioms TreeThree.Spine.rowSize
#print axioms TreeThree.Spine.depth
#print axioms TreeThree.Spine.reflect
#print axioms TreeThree.Spine.schedule
#print axioms TreeThree.Spine.realize
#print axioms TreeThree.Spine.longCount
#print axioms TreeThree.Spine.pair
#print axioms TreeThree.Spine.resets
#print axioms TreeThree.Spine.surplus
#print axioms TreeThree.Spine.deedlit
#print axioms TreeThree.Spine.colour
#print axioms TreeThree.Spine.lower
#print axioms TreeThree.Spine.comparison

-- Repeated power towers measured from the larger previous expression.
#print TreeThree.Spine.prior
#print TreeThree.Spine.twos
#check TreeThree.Spine.gap
#print axioms TreeThree.Spine.weakExp
#print axioms TreeThree.Spine.taller
#print axioms TreeThree.Spine.towerBelow
#print axioms TreeThree.Spine.repeated
#print axioms TreeThree.Spine.gap
#check TreeThree.Spine.factor
#print axioms TreeThree.Spine.doubling
#print axioms TreeThree.Spine.factor

-- Segment
#print TreeThree.Segment.liftRule
#print TreeThree.Segment.F
#print TreeThree.Segment.G
#print TreeThree.Segment.cascade
#print TreeThree.Segment.count
#check TreeThree.Segment.realize
#check TreeThree.Segment.comparison
#print axioms TreeThree.Segment.order
#print axioms TreeThree.Segment.reflectRow
#print axioms TreeThree.Segment.reflectSeal
#print axioms TreeThree.Segment.Form.mark
#print axioms TreeThree.Segment.avoidSix
#print axioms TreeThree.Segment.avoidSplit
#print axioms TreeThree.Segment.schedule
#print axioms TreeThree.Segment.realize
#print axioms TreeThree.Segment.F_ge
#print axioms TreeThree.Segment.G_ge
#print axioms TreeThree.Segment.beatsSpine
#print axioms TreeThree.Segment.resets
#print axioms TreeThree.Segment.colour
#print axioms TreeThree.Segment.lower
#print axioms TreeThree.Segment.comparison

-- Band
#print TreeThree.Band.times
#print TreeThree.Band.op
#print TreeThree.Band.twiceRank
#print TreeThree.Band.sweep
#print TreeThree.Band.count
#check TreeThree.Band.engine
#check TreeThree.Band.comparison
#check TreeThree.Band.gap
#check TreeThree.Band.distance
#print axioms TreeThree.Band.size
#print axioms TreeThree.Band.casesBand
#print axioms TreeThree.Band.avoidBody
#print axioms TreeThree.Band.Line.mark
#print axioms TreeThree.Band.avoidSix
#print axioms TreeThree.Band.avoidSplit
#print axioms TreeThree.Band.order
#print axioms TreeThree.Band.topGood
#print axioms TreeThree.Band.reflect
#print axioms TreeThree.Band.bottomGood
#print axioms TreeThree.Band.bottomPlay
#print axioms TreeThree.Band.reserve
#print axioms TreeThree.Band.engine
#print axioms TreeThree.Band.beatsSegment
#print axioms TreeThree.Band.repeatLe
#print axioms TreeThree.Band.towersLe
#print axioms TreeThree.Band.descend
#print axioms TreeThree.Band.finish
#print axioms TreeThree.Band.colour
#print axioms TreeThree.Band.lower
#print axioms TreeThree.Band.comparison
#print axioms TreeThree.Band.gap
#print axioms TreeThree.Band.distance

-- BandTail
#print TreeThree.BandTail.M
#print TreeThree.BandTail.I
#print TreeThree.BandTail.count
#print TreeThree.BandTail.prior
#check TreeThree.BandTail.comparison
#check TreeThree.BandTail.distance
#print axioms TreeThree.BandTail.reserved
#print axioms TreeThree.BandTail.singles
#print axioms TreeThree.BandTail.extra
#print axioms TreeThree.BandTail.second
#print axioms TreeThree.BandTail.finish
#print axioms TreeThree.BandTail.colour
#print axioms TreeThree.BandTail.lower
#print axioms TreeThree.BandTail.comparison
#print axioms TreeThree.BandTail.weakTower
#print axioms TreeThree.BandTail.distance

-- Joint
#print TreeThree.Joint.limit
#check TreeThree.Joint.pairExample
#check TreeThree.Joint.comparison
#check TreeThree.Joint.packed
#print axioms TreeThree.Joint.subset
#print axioms TreeThree.Joint.mono
#print axioms TreeThree.Joint.descent
#print axioms TreeThree.Joint.le
#print axioms TreeThree.Joint.cap
#print axioms TreeThree.Joint.pairExample
#print axioms TreeThree.Joint.strict
#print axioms TreeThree.Joint.native
#print axioms TreeThree.Joint.reduced
#print axioms TreeThree.Joint.upper
#print axioms TreeThree.Joint.comparison
#print axioms TreeThree.Joint.packed

-- Bracket
#print TreeThree.Bracket.score
#print TreeThree.Bracket.low
#print TreeThree.Bracket.high
#check TreeThree.Bracket.interval
#check TreeThree.Bracket.bounds
#check TreeThree.Bracket.packed
#print axioms TreeThree.Bracket.formula
#print axioms TreeThree.Bracket.strict
#print axioms TreeThree.Bracket.inverse
#print axioms TreeThree.Bracket.admissible
#print axioms TreeThree.Bracket.interval
#print axioms TreeThree.Bracket.bounds
#print axioms TreeThree.Bracket.packed

-- Two openings suffice. All four-vertex continuations for E₀.
#check TreeThree.OpeningTwo.joint
#check TreeThree.OpeningTwo.exactTwo
#check TreeThree.OpeningFour.split
#check TreeThree.OpeningFour.oneOpening
#print axioms TreeThree.OpeningOffset.offset
#print axioms TreeThree.OpeningHC.colour
#print axioms TreeThree.OpeningHC.joint
#print axioms TreeThree.OpeningCB.transfer
#print axioms TreeThree.OpeningBD.transfer
#print axioms TreeThree.OpeningIB.transfer
#print axioms TreeThree.OpeningStar.transfer
#print axioms TreeThree.OpeningChain.chainToStar
#print axioms TreeThree.OpeningGroup.fToC
#print axioms TreeThree.OpeningGroup.gToC
#print axioms TreeThree.OpeningAD.transfer
#print axioms TreeThree.OpeningFive.drops
#print axioms TreeThree.OpeningFive.joint
#print axioms TreeThree.OpeningFive.exactFive
#print axioms TreeThree.OpeningTwo.gaps
#print axioms TreeThree.OpeningTwo.joint
#print axioms TreeThree.OpeningTwo.exactTwo
#print axioms TreeThree.OpeningTwo.wPair
#print axioms TreeThree.OpeningTwo.ifD
#print axioms Alphabet.mem_rooted
#print axioms TreeThree.OpeningRename.listed
#print axioms TreeThree.OpeningFour.valid
#print axioms TreeThree.OpeningFour.cover
#print axioms TreeThree.OpeningFour.split
#print axioms TreeThree.OpeningFour.oneOpening

-- A two-branch ceiling for play after the optimal opening
#print TreeThree.OpeningCeiling.limit
#check TreeThree.OpeningCeiling.oldLength
#check TreeThree.OpeningCeiling.bounds
#print axioms TreeThree.OpeningCeiling.casesTwo
#print axioms TreeThree.OpeningCeiling.forkCut
#print axioms TreeThree.OpeningCeiling.pathCut
#print axioms TreeThree.OpeningCeiling.oldLength
#print axioms TreeThree.OpeningCeiling.discarded
#print axioms TreeThree.OpeningCeiling.restricted
#print axioms TreeThree.OpeningCeiling.upper
#print axioms TreeThree.OpeningCeiling.monotone
#print axioms TreeThree.OpeningCeiling.interval
#print axioms TreeThree.OpeningCeiling.bounds
#print axioms TreeThree.OpeningCeiling.packed

-- Staging and the two finite regions
#print axioms TreeThree.Capacity.jump
#print axioms TreeThree.Capacity.stages
#print axioms TreeThree.Capacity.Rectangle.size
#print axioms TreeThree.Capacity.rectangleJump
#print axioms TreeThree.Capacity.digits
#check TreeThree.Capacity.certified
#print axioms TreeThree.Capacity.certified
#print axioms TreeThree.Capacity.funding
#print axioms TreeThree.Capacity.mixedPrefix
#print axioms TreeThree.Capacity.available
#check TreeThree.Capacity.concrete
#print axioms TreeThree.Capacity.concrete

-- Fourteen comparisons and an optimal opening
#print axioms TreeThree.EPrelude.extend
#print axioms TreeThree.EChain.reflection
#print axioms TreeThree.ESix.discard
#print axioms TreeThree.ESix.remaining
#print axioms TreeThree.ESix.colour
#print axioms TreeThree.ECopies.replay
#print axioms TreeThree.EJPrelude.extend
#print axioms TreeThree.EJ.reflection
#print axioms TreeThree.EThree.discard
#print axioms TreeThree.EThree.remaining
#print axioms TreeThree.EFunded.transfer
#print axioms TreeThree.EKOne.bound
#print axioms TreeThree.ELOne.transfer
#print axioms TreeThree.EKTwo.reflect
#print axioms TreeThree.EKTwo.reverse
#print axioms TreeThree.EKTwo.bound
#print axioms TreeThree.OpeningOne.all
#check TreeThree.OpeningOne.gap
#print axioms TreeThree.OpeningOne.gap
#print axioms TreeThree.OpeningOne.strict
#print axioms TreeThree.OpeningOne.colour
#check TreeThree.OpeningOne.joint
#print axioms TreeThree.OpeningOne.joint
#check TreeThree.OpeningOne.tree
#print axioms TreeThree.OpeningOne.tree

-- Restrict successful matches and retain only the fork
#print axioms TreeThree.Trim.descent
#print axioms TreeThree.Trim.project
#print axioms TreeThree.Trim.wf
#print axioms TreeThree.Trim.simulation
#print axioms TreeThree.Trim.cap
#print axioms TreeThree.Trim.comparison
#print axioms TreeThree.Trim.bounds
#print axioms TreeThree.Trim.packed
#check TreeThree.Trim.sharp
#print axioms TreeThree.Trim.sharp
#print axioms TreeThree.Trim.previous
#check TreeThree.Trim.gridFormula
#print axioms TreeThree.Trim.gridFormula
#print axioms TreeThree.Trim.square
#print axioms TreeThree.Trim.triangular
#print axioms TreeThree.Trim.unbounded
#print axioms TreeThree.SingleCeiling.packedFork
#print axioms TreeThree.SingleCeiling.sequence
#print axioms TreeThree.SingleCeiling.scoreCap
#print axioms TreeThree.SingleCeiling.comparison
#print axioms TreeThree.OpeningOne.upper
#print axioms TreeThree.OpeningOne.interval
#check TreeThree.OpeningOne.bounds
#print axioms TreeThree.OpeningOne.bounds
#print axioms TreeThree.OpeningOne.packed

-- Complete sweeps and improved input interval
#print axioms TreeThree.AfterBand.colourAt
#print axioms TreeThree.AfterBand.lowerAt
#print axioms TreeThree.AfterBand.distanceAt
#print axioms TreeThree.AfterBand.many
#print axioms TreeThree.AfterBand.colour
#print axioms TreeThree.AfterBand.lower
#check TreeThree.AfterBand.distance
#print axioms TreeThree.AfterBand.distance
#check TreeThree.AfterBand.comparison
#print axioms TreeThree.AfterBand.comparison
#print axioms TreeThree.Window.exactTests
#print axioms TreeThree.Window.fit
#print axioms TreeThree.Window.sandwich
#print axioms TreeThree.Window.largeCount
#check TreeThree.Window.interval
#print axioms TreeThree.Window.interval
#check TreeThree.Window.bounds
#print axioms TreeThree.Window.bounds

-- The next move after D and the full-game transfer
#print axioms TreeThree.Fourth.audited
#print axioms TreeThree.Fourth.cover
#print axioms TreeThree.Fourth.split
#print axioms TreeThree.DFour.valid
#print axioms TreeThree.DFour.cover
#print axioms TreeThree.DFour.split
#print axioms TreeThree.DFour.short
#print axioms TreeThree.DFour.antichain
#print axioms TreeThree.DFour.best_iff
#print axioms TreeThree.DFour.someWinner
#print axioms TreeThree.DFour.atTree
#check TreeThree.DFour.joint
#print axioms TreeThree.DFour.joint

-- Guarded repetitions at a changing rank
#print axioms TreeThree.Guard.baseOrder
#print axioms TreeThree.Guard.Code.compare
#print axioms TreeThree.Guard.Code.noOrdinary
#print axioms TreeThree.Guard.Code.avoidSix
#print axioms TreeThree.Guard.Code.avoidSplit
#print axioms TreeThree.Guard.opening
#print axioms TreeThree.Guard.roomL
#print axioms TreeThree.Guard.room
#print axioms TreeThree.Guard.wavePlay
#print axioms TreeThree.Guard.finish
#print axioms TreeThree.Guard.colour
#print axioms TreeThree.Guard.lower
#check TreeThree.Guard.distance
#print axioms TreeThree.Guard.distance
#check TreeThree.Guard.comparison
#print axioms TreeThree.Guard.comparison
#print axioms TreeThree.GuardWindow.stronger
#print axioms TreeThree.GuardWindow.interval
#check TreeThree.GuardWindow.bounds
#print axioms TreeThree.GuardWindow.bounds

-- The two surviving fourth moves
#print axioms TreeThree.DGoal.partition
#print axioms TreeThree.DModel.general
#print axioms TreeThree.DModel.original
#print axioms TreeThree.DModel.size
#print axioms TreeThree.DModel.mark
#print axioms TreeThree.DPrelude.ready
#print axioms TreeThree.DShort.works
#print axioms TreeThree.DSib.reflection
#print axioms TreeThree.DSib.works
#print axioms TreeThree.DBin.reflect
#print axioms TreeThree.DBin.works
#print axioms TreeThree.DGoal.common
#print axioms TreeThree.DGoal.inside
#print axioms TreeThree.DGoal.transfer
#print axioms TreeThree.DGoal.shortBound
#check TreeThree.DTwo.gap
#print axioms TreeThree.DTwo.gap
#print axioms TreeThree.DTwo.winner
#print axioms TreeThree.DTwo.colour
#print axioms TreeThree.DTwo.F_wins
#print axioms TreeThree.DTwo.L_wins
#print axioms TreeThree.DTwo.joint
#check TreeThree.DTwo.tree
#print axioms TreeThree.DTwo.tree

-- Every optimal history
#print axioms TreeThree.DUnique.reverse
#print axioms TreeThree.DUnique.canonical
#print axioms TreeThree.DUnique.prefix
#print axioms TreeThree.Oriented.orient
#print axioms TreeThree.Oriented.early
#print axioms TreeThree.Plant.full
#print axioms TreeThree.Plant.positive
#print axioms TreeThree.Blocks.boundary
#check TreeThree.Blocks.all
#print axioms TreeThree.Blocks.all
#print axioms TreeThree.Forced.colour
#print axioms TreeThree.Forced.two
#check TreeThree.Forced.three
#print axioms TreeThree.Forced.three

-- Independent counters at each fan width
#print axioms TreeThree.FanGuard.Code.compare
#print axioms TreeThree.FanGuard.Code.noNarrow
#print axioms TreeThree.FanGuard.Limit.six
#print axioms TreeThree.FanGuard.quartic
#print axioms TreeThree.FanGuard.room
#print axioms TreeThree.FanGuard.stack
#print axioms TreeThree.FanGuard.wavePlay
#print axioms TreeThree.FanGuard.paid
#print axioms TreeThree.FanGuard.powerPlay
#print axioms TreeThree.FanGuard.restart
#print axioms TreeThree.FanGuard.sizes
#print axioms TreeThree.FanGuard.finish
#print axioms TreeThree.FanGuard.colour
#print axioms TreeThree.FanGuard.lower
#check TreeThree.FanGuard.distance
#print axioms TreeThree.FanGuard.distance
#check TreeThree.FanGuard.comparison
#print axioms TreeThree.FanGuard.comparison
#print axioms TreeThree.FanWindow.stronger
#print axioms TreeThree.FanWindow.interval
#print axioms TreeThree.FanWindow.bounds

-- Terminal payloads reduce to a single integer
#print axioms TreeThree.PayloadOrder.reflect
#print axioms TreeThree.PayloadCode.valid
#print axioms TreeThree.PayloadCode.size
#print axioms TreeThree.PayloadCode.reflect
#print axioms TreeThree.PayloadBound.sequence
#check TreeThree.PayloadBound.cap
#print axioms TreeThree.PayloadBound.cap
#print axioms TreeThree.PayloadBound.upper
#print axioms TreeThree.PayloadBound.interval
#check TreeThree.PayloadBound.bounds
#print axioms TreeThree.PayloadBound.bounds
#print axioms TreeThree.PayloadBound.packed

-- Forced phases and the terminal countdown
#print axioms TreeThree.Phase.separate
#print axioms TreeThree.Phase.boundaries
#check TreeThree.Phase.combIff
#print axioms TreeThree.Phase.combIff
#print axioms TreeThree.Phase.layerAt
#print axioms TreeThree.Phase.all
#check TreeThree.Phase.three
#print axioms TreeThree.Phase.three
#print axioms TreeThree.Phase.assemble
#print axioms TreeThree.Phase.finalLayer
#check TreeThree.Phase.last
#print axioms TreeThree.Phase.last

-- The fifth turn and shared continuations
#print axioms TreeThree.T5.ready
#print axioms TreeThree.T5.common
#check TreeThree.T5.both
#print axioms TreeThree.T5.both
#print axioms TreeThree.T5.transfer
#print axioms TreeThree.T5Short.gain
#print axioms TreeThree.T5Short.chain
#print axioms TreeThree.T5Short.stars
#check TreeThree.T5Short.strict
#print axioms TreeThree.T5Short.strict
#print axioms TreeThree.T5Wide.wide
#print axioms TreeThree.T5Wide.both
#check TreeThree.T5Wide.openGame
#print axioms TreeThree.T5Wide.openGame

-- Outer fans
#print axioms TreeThree.HighFan.opening
#print axioms TreeThree.HighFan.paid
#print axioms TreeThree.HighFan.powerPlay
#print axioms TreeThree.HighFan.finish
#print axioms TreeThree.HighFan.tail
#print axioms TreeThree.HighFan.colour
#print axioms TreeThree.HighFan.lower
#check TreeThree.HighFan.distance
#print axioms TreeThree.HighFan.distance
#print axioms TreeThree.HighFan.comparison

-- Replaying common continuations
#print axioms TreeThree.SafePair.represent
#print axioms TreeThree.SafePair.good
#print axioms TreeThree.SafePair.order
#print axioms TreeThree.SafeGrowth.replay
#check TreeThree.SafeGrowth.step
#print axioms TreeThree.SafeGrowth.step
#print axioms TreeThree.SafeGrowth.repeatGain
#print axioms TreeThree.SafeGrowth.both
#print axioms TreeThree.SafeGrowth.lowWrap
#print axioms TreeThree.SafeGrowth.ramp
#print axioms TreeThree.SafeGrowth.funds
#print axioms TreeThree.SafeGrowth.paid
#print axioms TreeThree.SafeMark.reflect
#print axioms TreeThree.SafeMark.fee
#print axioms TreeThree.SafeMark.good
#print axioms TreeThree.SafeMark.order
#print axioms TreeThree.SafeGrowth.blocks
#check TreeThree.SafeGrowth.jumpStep
#print axioms TreeThree.SafeGrowth.jumpStep
#print axioms TreeThree.SafeGrowth.jumps
#print axioms TreeThree.SafeGrowth.jumpMany
#print axioms TreeThree.SafeGrowth.jumpGrowth
#print axioms TreeThree.SafeGrowth.jumpLt
#print axioms TreeThree.SafeSeed.seed
#print axioms TreeThree.SafeSeed.large
#print axioms TreeThree.SafeBound.held
#print axioms TreeThree.SafeBound.play
#print axioms TreeThree.SafeBound.both
#print axioms TreeThree.SafeBound.colour
#print axioms TreeThree.SafeBound.lower
#check TreeThree.SafeBound.growth
#print axioms TreeThree.SafeBound.growth
#print axioms TreeThree.SafeBound.comparison
#print axioms TreeThree.SafeLead.triple
#print axioms TreeThree.SafeLead.lead
#print axioms TreeThree.SafeCredit.extend
#print axioms TreeThree.SafeCredit.credit
#print axioms TreeThree.SafeBoost.loaded
#print axioms TreeThree.SafeBoost.both
#check TreeThree.SafeBoost.steps
#print axioms TreeThree.SafeBoost.steps
#print axioms TreeThree.SafeBoost.colour
#check TreeThree.SafeBoost.lower
#print axioms TreeThree.SafeBoost.lower
#check TreeThree.SafeBoost.growth
#print axioms TreeThree.SafeBoost.growth
#check TreeThree.SafeBoost.comparison
#print axioms TreeThree.SafeBoost.comparison

-- Bounds on intermediate turns
#print axioms TreeThree.Ternary.floor
#print axioms TreeThree.Ternary.bound
#check TreeThree.Ternary.step
#print axioms TreeThree.Ternary.step
#print axioms TreeThree.LowFork.lift
#check TreeThree.LowFork.step
#print axioms TreeThree.LowFork.step
#print axioms TreeThree.LowFork.atV
#print axioms TreeThree.ClockMath.binaryMono
#print axioms TreeThree.ClockMath.ternaryMono
#print axioms TreeThree.ClockMath.inverse
#print axioms TreeThree.PhaseBounds.forward
#print axioms TreeThree.PhaseBounds.backward
#check TreeThree.PhaseBounds.windows
#print axioms TreeThree.PhaseBounds.windows
#check TreeThree.PhaseBounds.ceilings
#print axioms TreeThree.PhaseBounds.ceilings
#check TreeThree.PhaseBounds.bounds
#print axioms TreeThree.PhaseBounds.bounds

-- The final trees of the individual phases
#print axioms TreeThree.LastStar.least
#print axioms TreeThree.LastStar.ofBlock
#print axioms TreeThree.LastStar.starLeast
#print axioms TreeThree.LastStar.forkLeast
#check TreeThree.LastStar.high
#print axioms TreeThree.LastStar.high
#check TreeThree.LastStar.low
#print axioms TreeThree.LastStar.low
#print axioms TreeThree.LastBlue.terminal
#print axioms TreeThree.LastBlue.colour
#print axioms TreeThree.LastBlue.blue
#print axioms TreeThree.LastBlue.two
#check TreeThree.LastBlue.three
#print axioms TreeThree.LastBlue.three
#check TreeThree.Phase.lastLayer
#print axioms TreeThree.Phase.lastLayer
#check TreeThree.Phase.lastCherry
#print axioms TreeThree.Phase.lastCherry

-- Every affordable alternative must appear
#print axioms TreeThree.MustPlay.suffix
#print axioms TreeThree.MustPlay.initial
#check TreeThree.MustPlay.chronological
#print axioms TreeThree.MustPlay.chronological
#print axioms TreeThree.MustPlay.menu
#print axioms TreeThree.MustPlay.both
#print axioms TreeThree.MustPlay.colour
#check TreeThree.MustPlay.three
#print axioms TreeThree.MustPlay.three

-- Layered coding and the forced fifth move
#print axioms TreeThree.Ladder.shellCases
#print axioms TreeThree.Ladder.protect
#print axioms TreeThree.Ladder.reflect
#print axioms TreeThree.Ladder.buildCost
#print axioms TreeThree.Ladder.replay
#print axioms TreeThree.Ladder.covers
#check TreeThree.Ladder.price
#print axioms TreeThree.Ladder.price
#print axioms TreeThree.Ladder.early
#print axioms TreeThree.Ladder.billBound
#print axioms TreeThree.Ladder.payable
#print axioms TreeThree.Ladder.penalty
#print axioms TreeThree.Ladder.delay
#check TreeThree.Ladder.delayed
#print axioms TreeThree.Ladder.delayed
#print axioms TreeThree.Fifth.hasOther
#print axioms TreeThree.Fifth.unique
#check TreeThree.Fifth.choice
#print axioms TreeThree.Fifth.choice
#print axioms TreeThree.Fifth.fromFour
#print axioms TreeThree.Fifth.afterFive
#print axioms TreeThree.Fifth.exactResidual
#print axioms TreeThree.Fifth.colour
#check TreeThree.Fifth.three
#print axioms TreeThree.Fifth.three
#print axioms TreeThree.Fifth.span
#print axioms TreeThree.Fifth.length
#print axioms TreeThree.Fifth.occurs
#print axioms TreeThree.Fifth.bigger
#print axioms TreeThree.Fifth.late
#print axioms TreeThree.Fifth.other
#print axioms TreeThree.Fifth.longStart
#check TreeThree.Fifth.delayThree
#print axioms TreeThree.Fifth.delayThree

-- Counting actual endings in two coordinates
#print axioms TreeThree.TwoCoord.cutEq
#print axioms TreeThree.TwoCoord.drain
#print axioms TreeThree.TwoCoord.classify
#print axioms TreeThree.TwoCoord.achieve
#print axioms TreeThree.TwoCoord.unique
#print axioms TreeThree.TwoCoord.count
#print axioms TreeThree.TwoCoord.blockCount
#print axioms TreeThree.TwoCoord.shapeUnique
#print axioms TreeThree.TwoCoord.every
#print axioms TreeThree.TwoCoord.common
#check TreeThree.TwoCoord.suffixCount
#print axioms TreeThree.TwoCoord.suffixCount
#print axioms TreeThree.TwoCoord.everyTail
#print axioms TreeThree.TwoCoord.endCount
#print axioms TreeThree.TwoCoord.totalWidth
#print axioms TreeThree.TwoCoord.fixedSizes
#print axioms TreeThree.TwoCoord.finalLines
#print axioms TreeThree.TwoCoord.windowCount
#print axioms TreeThree.TwoCoord.widthStep
#check TreeThree.TwoCoord.intervalCount
#print axioms TreeThree.TwoCoord.intervalCount
#check TreeThree.TwoCoord.twoEndings
#print axioms TreeThree.TwoCoord.twoEndings

-- Marker hierarchies and the diagonal lower bound
#print axioms TreeThree.BoostNext.Scheme.blocks
#print axioms TreeThree.BoostNext.Scheme.step
#print axioms TreeThree.BoostNext.good
#print axioms TreeThree.BoostNext.order
#print axioms TreeThree.BoostNext.sound
#print axioms TreeThree.BoostNext.scale
#print axioms TreeThree.BoostNext.can
#print axioms TreeThree.BoostNext.replay
#print axioms TreeThree.BoostNext.unmark
#print axioms TreeThree.BoostNext.topOrder
#print axioms TreeThree.BoostNext.compare
#print axioms TreeThree.BoostNext.highLevel
#print axioms TreeThree.BoostNext.paid
#print axioms TreeThree.BoostNext.diagonal
#print axioms TreeThree.BoostNext.global
#print axioms TreeThree.BoostNext.around
#print axioms TreeThree.BoostNext.margin
#check TreeThree.BoostNext.cheap
#print axioms TreeThree.BoostNext.cheap
#print axioms TreeThree.BoostNext.play
#print axioms TreeThree.BoostNext.both
#print axioms TreeThree.BoostNext.colour
#print axioms TreeThree.BoostNext.lower
#print axioms TreeThree.BoostNext.steps
#check TreeThree.BoostNext.growth
#print axioms TreeThree.BoostNext.growth
#check TreeThree.BoostNext.comparison
#print axioms TreeThree.BoostNext.comparison
#print axioms TreeThree.BoostWindow.windows
#print axioms TreeThree.BoostWindow.gainW
#print axioms TreeThree.BoostWindow.gainV
#print axioms TreeThree.BoostWindow.recursiveGain
#print axioms TreeThree.BoostWindow.retain
#check TreeThree.BoostWindow.bounds
#print axioms TreeThree.BoostWindow.bounds

-- Conditions for an additional turn in the upper bound
#print axioms TreeThree.ExtraCap.jump
#print axioms TreeThree.ExtraCap.forest
#print axioms TreeThree.ExtraCap.branching
#print axioms TreeThree.ExtraCap.chain
#print axioms TreeThree.ExtraCap.rootOne

-- Strict lower projection and transfer of the fifth-move decision
#print axioms TreeThree.BoostWindow.previousAtV
#check TreeThree.BoostWindow.strictU
#print axioms TreeThree.BoostWindow.strictU
#check TreeThree.BoostWindow.strictScore
#print axioms TreeThree.BoostWindow.strictScore
#print axioms TreeThree.Fifth.atWideIff
#print axioms TreeThree.Fifth.atFrontIff
#print axioms TreeThree.Fifth.atHeightIff
#print axioms TreeThree.Fifth.fourIff
#print axioms TreeThree.Fifth.atTreeIff
#print axioms TreeThree.Fifth.compare
#check TreeThree.Fifth.tie
#print axioms TreeThree.Fifth.tie
#print axioms TreeThree.Fifth.joint
#print axioms TreeThree.Fifth.endpoints
#check TreeThree.Fifth.tree
#print axioms TreeThree.Fifth.tree

-- Four terminal labels from turn six
#print axioms TreeThree.FourLabels.bounded
#print axioms TreeThree.FourLabels.valid
#print axioms TreeThree.FourLabels.size
#print axioms TreeThree.FourLabels.reflect
#print axioms TreeThree.FourLabels.sequence
#print axioms TreeThree.FourLabels.cap
#print axioms TreeThree.FourLabels.interval
#print axioms TreeThree.FourLabels.windows
#check TreeThree.FourLabels.bounds
#print axioms TreeThree.FourLabels.bounds
#print axioms TreeThree.FourLabels.packed

-- Receiving the extra turn under interleaved sum cuts
#print axioms TreeThree.ExtraCap.eraseRight
#print axioms TreeThree.ExtraCap.eraseUnit
#print axioms TreeThree.ExtraCap.sumSpare
#check TreeThree.ExtraCap.interleave
#print axioms TreeThree.ExtraCap.interleave

-- Recovering the long tag after either branched choice
#print axioms TreeThree.SixThin.uniform
#print axioms TreeThree.SixThin.reflect
#print axioms TreeThree.SixCode.recover
#print axioms TreeThree.SixCode.good
#print axioms TreeThree.SixCode.separate
#print axioms TreeThree.SixReplay.reflect
#print axioms TreeThree.SixReplay.replay
#print axioms TreeThree.SixReplay.gain
#print axioms TreeThree.SixReplay.both
#check TreeThree.SixReplay.margin
#print axioms TreeThree.SixReplay.margin
#check TreeThree.SixReplay.strict
#print axioms TreeThree.SixReplay.strict
#print axioms TreeThree.SixReplay.seventh

-- Turn six in both optimal histories
#print axioms TreeThree.SixClass.cover
#print axioms TreeThree.SixClass.doubleAllowed
#print axioms TreeThree.SixClass.choice
#print axioms TreeThree.SixClass.afterSix
#print axioms TreeThree.SixClass.split
#print axioms TreeThree.SixClass.exactResidual
#check TreeThree.SixClass.Prefix.iff
#print axioms TreeThree.SixClass.Prefix.iff
#print axioms TreeThree.SixClass.sixth
#print axioms TreeThree.SixClass.prependSix
#check TreeThree.SixClass.three
#print axioms TreeThree.SixClass.three
#print axioms TreeThree.SixClass.colour
#print axioms TreeThree.SixClass.clock
#print axioms TreeThree.SixClass.allIff
#print axioms TreeThree.SixClass.branchStrict
#print axioms TreeThree.SixClass.joint
#print axioms TreeThree.SixClass.endpoints
#check TreeThree.SixClass.tree
#print axioms TreeThree.SixClass.tree
#print axioms TreeThree.SixClass.compare
#print axioms TreeThree.SixClass.tie

-- Encoding the remaining side choices
#print axioms TreeThree.SevenArms.order
#print axioms TreeThree.SevenArms.make
#print axioms TreeThree.SevenArms.reflect
#print axioms TreeThree.SevenCode.good
#print axioms TreeThree.SevenCode.size
#print axioms TreeThree.SevenCode.recover
#print axioms TreeThree.SevenCode.separate

-- The second diagonal hierarchy
#print axioms TreeThree.DiagonalNext.old
#print axioms TreeThree.DiagonalNext.global
#print axioms TreeThree.DiagonalNext.diagonal
#print axioms TreeThree.DiagonalNext.can
#print axioms TreeThree.DiagonalNext.play
#print axioms TreeThree.DiagonalNext.both
#print axioms TreeThree.DiagonalNext.colour
#print axioms TreeThree.DiagonalNext.lower
#print axioms TreeThree.DiagonalNext.steps
#check TreeThree.DiagonalNext.growth
#print axioms TreeThree.DiagonalNext.growth
#check TreeThree.DiagonalNext.comparison
#print axioms TreeThree.DiagonalNext.comparison

-- Ordering the upper estimates
#print axioms TreeThree.ExtraCap.Syntax.mono
#print axioms TreeThree.ExtraCap.Syntax.two
#print axioms TreeThree.ExtraCap.Syntax.fork
#print axioms TreeThree.ExtraCap.four
#print axioms TreeThree.ExtraCap.payload
#print axioms TreeThree.ExtraCap.fork
#print axioms TreeThree.ExtraCap.three

-- Turn seven, including sides that do not embed into the large tag
#print axioms TreeThree.SixClass.seven
#print axioms TreeThree.SevenReplay.replay
#check TreeThree.SevenReplay.margin
#print axioms TreeThree.SevenReplay.margin
#print axioms TreeThree.SevenReplay.skip
#print axioms TreeThree.Seven.choice
#print axioms TreeThree.Seven.valid
#print axioms TreeThree.Seven.seventh
#check TreeThree.Seven.three
#print axioms TreeThree.Seven.three

-- Six canonical histories through turn seven
#print axioms TreeThree.SixClass.Prefix.Ready.snoc
#print axioms TreeThree.SevenClocks.split
#print axioms TreeThree.SevenClocks.colour
#print axioms TreeThree.SevenClocks.allIff
#print axioms TreeThree.SevenClocks.winsIff
#print axioms TreeThree.SevenClocks.joint
#print axioms TreeThree.SevenClocks.endpoints
#check TreeThree.SevenClocks.tree
#print axioms TreeThree.SevenClocks.tree
#check TreeThree.SevenClocks.sameWinners
#print axioms TreeThree.SevenClocks.sameWinners

-- Phase bounds after the second diagonal
#print axioms TreeThree.DiagonalNext.oldFloor
#print axioms TreeThree.DiagonalNext.gainW
#print axioms TreeThree.DiagonalNext.gainV
#print axioms TreeThree.DiagonalNext.recursiveGain
#print axioms TreeThree.DiagonalNext.previousAtV
#print axioms TreeThree.DiagonalNext.strictU
#print axioms TreeThree.DiagonalNext.strictScore
#print axioms TreeThree.DiagonalNext.windows
#check TreeThree.DiagonalNext.bounds
#print axioms TreeThree.DiagonalNext.bounds

-- An extra turn under all four upper estimates
#print axioms TreeThree.ExtraCap.repaint
#print axioms TreeThree.ExtraCap.unary
#print axioms TreeThree.ExtraCap.history
#print axioms TreeThree.ExtraCap.raw
#print axioms TreeThree.ExtraCap.scoreClose
#print axioms TreeThree.ExtraCap.ending
#print axioms TreeThree.ExtraCap.Pool.writeReflect
#print axioms TreeThree.ExtraCap.Pool.wide
#print axioms TreeThree.ExtraCap.Pool.colourBlock
#print axioms TreeThree.ExtraCap.reserve
#print axioms TreeThree.ExtraCap.extra
#print axioms TreeThree.ExtraCap.room
#check TreeThree.ExtraCap.bounds
#print axioms TreeThree.ExtraCap.bounds
#print axioms TreeThree.ExtraCap.packed

-- Quantifying the two changes to the interval
#print axioms TreeThree.ScoreGrowth.separation
#check TreeThree.ScoreGrowth.doubleJump
#print axioms TreeThree.ScoreGrowth.doubleJump
#print axioms TreeThree.ScoreGrowth.jump
#print axioms TreeThree.ScoreGrowth.many
#print axioms TreeThree.ScoreGrowth.nextBudget
#check TreeThree.ScoreGrowth.lower
#print axioms TreeThree.ScoreGrowth.lower
#check TreeThree.ScoreGrowth.both
#print axioms TreeThree.ScoreGrowth.both

-- Spending the extra turn across both pure phases
#print axioms TreeThree.ExtraCap.Gain.moreHigh
#print axioms TreeThree.ExtraCap.Gain.moreLow
#print axioms TreeThree.ExtraCap.shifted
#print axioms TreeThree.ExtraCap.amplifiedRoom
#print axioms TreeThree.ExtraCap.pureRoom
#print axioms TreeThree.ExtraCap.amplified
#print axioms TreeThree.ExtraCap.shiftedLimit
#print axioms TreeThree.ExtraCap.margin
#check TreeThree.ExtraCap.refinedBounds
#print axioms TreeThree.ExtraCap.refinedBounds
#print axioms TreeThree.ExtraCap.refinedPacked

-- Strict improvements to all three clocks and to the endgame score
#print axioms TreeThree.Narrow.shiftedLimit
#print axioms TreeThree.Narrow.margin
#print axioms TreeThree.Narrow.ceilings
#check TreeThree.Narrow.windows
#print axioms TreeThree.Narrow.windows
#check TreeThree.Narrow.upperJump
#print axioms TreeThree.Narrow.upperJump
#check TreeThree.Narrow.bounds
#print axioms TreeThree.Narrow.bounds

-- Optimal completions of canonical histories
#print axioms TreeThree.SevenClocks.completionIff
#print axioms TreeThree.SevenClocks.attained
#print axioms TreeThree.SevenClocks.forced

-- Mixed leaves, including one tree moved into the prefix
#print axioms TreeThree.MixedShape.forest
#print axioms TreeThree.MixedShape.classify
#print axioms TreeThree.MixedOrder.cancel
#print axioms TreeThree.MixedOrder.frameMatch
#print axioms TreeThree.MixedOrder.reflect
#print axioms TreeThree.MixedLow.size
#print axioms TreeThree.MixedLow.avoid
#print axioms TreeThree.MixedLow.good
#print axioms TreeThree.MixedLow.reflect
#print axioms TreeThree.MixedLow.cross
#print axioms TreeThree.MixedFront.play
#print axioms TreeThree.MixedFront.casesFront
#print axioms TreeThree.MixedFront.separate

-- Two green leaves and the possibility of a repeated tag
#print axioms TreeThree.GreensShape.forest
#print axioms TreeThree.GreensShape.classify
#print axioms TreeThree.GreensFront.play
#print axioms TreeThree.GreensFront.casesFront
#print axioms TreeThree.GreensFront.separate
#print axioms TreeThree.GreensOrder.compare
#print axioms TreeThree.GreensOrder.reflect
#print axioms TreeThree.GreensLow.size
#print axioms TreeThree.GreensLow.avoid
#print axioms TreeThree.GreensLow.good
#print axioms TreeThree.GreensLow.reflect
#print axioms TreeThree.GreensLow.cross
#print axioms TreeThree.GreensLow.mark
#print axioms TreeThree.GreensLow.eligible
#print axioms TreeThree.GreensLow.fee

-- Replaying interleaved trees, with both strict losses
#print axioms TreeThree.LeafReplay.trim
#print axioms TreeThree.LeafReplay.represent
#print axioms TreeThree.LeafReplay.reflect
#print axioms TreeThree.LeafReplay.valid
#print axioms TreeThree.LeafReplay.replay
#print axioms TreeThree.LeafReplay.bound
#print axioms TreeThree.LeafLoss.mixed
#print axioms TreeThree.LeafLoss.greens
#print axioms TreeThree.LeafLoss.losses
#print axioms TreeThree.LeafLoss.both

-- The seventh move has two blue leaves in every optimum
#print axioms TreeThree.Seventh.gaps
#check TreeThree.Seventh.margin
#print axioms TreeThree.Seventh.margin
#print axioms TreeThree.Seventh.exactResidual
#print axioms TreeThree.Seventh.seventh
#check TreeThree.Seventh.three
#print axioms TreeThree.Seventh.three
#print axioms TreeThree.Seventh.wins
#print axioms TreeThree.Seventh.attained
#print axioms TreeThree.Seventh.endpoints
#check TreeThree.Seventh.tree
#print axioms TreeThree.Seventh.tree
#print axioms TreeThree.Seventh.strict
#print axioms TreeThree.Seventh.compare
#print axioms TreeThree.Seventh.tie

-- How a spare tag changes comparisons between the two residual games
#check TreeThree.Spare.criterion
#print axioms TreeThree.Spare.criterion
#check TreeThree.Spare.paid
#print axioms TreeThree.Spare.paid
#print axioms TreeThree.Spare.price
#print axioms TreeThree.Spare.one
#check TreeThree.Spare.opposite
#print axioms TreeThree.Spare.opposite

-- Comparing the two openings with one extra vertex per turn
#print axioms TreeThree.Shift.Order.row
#print axioms TreeThree.Shift.Clean.avoid
#print axioms TreeThree.Shift.tag
#print axioms TreeThree.Shift.exchange
#print axioms TreeThree.Shift.unitTag
#check TreeThree.ShiftClass.classify
#print axioms TreeThree.ShiftClass.classify
#print axioms TreeThree.ShiftGood.valid
#print axioms TreeThree.ShiftGood.low
#print axioms TreeThree.ShiftGood.unitValid
#print axioms TreeThree.ShiftGood.unitLow
#print axioms TreeThree.ShiftGood.unitLowIff
#print axioms TreeThree.ShiftOrder.changeSide
#print axioms TreeThree.ShiftOrder.reflect
#print axioms TreeThree.ShiftOrder.unitReflectAll
#check TreeThree.ShiftOrder.unitReflect
#print axioms TreeThree.ShiftOrder.unitReflect
#print axioms TreeThree.ShiftCross.cross
#print axioms TreeThree.ShiftCross.paidCross
#print axioms TreeThree.ShiftReplay.reflect
#print axioms TreeThree.ShiftReplay.encode
#print axioms TreeThree.ShiftReplay.replay
#print axioms TreeThree.ShiftReplay.paidRules
#check TreeThree.ShiftReplay.paid
#print axioms TreeThree.ShiftReplay.paid
#print axioms TreeThree.ShiftBonus.contains
#print axioms TreeThree.ShiftBonus.green
#print axioms TreeThree.ShiftBonus.reflect
#print axioms TreeThree.ShiftBonus.cross
#print axioms TreeThree.ShiftTail.tail
#print axioms TreeThree.ShiftOne.fee
#print axioms TreeThree.ShiftOne.valid
#print axioms TreeThree.ShiftOne.rules
#check TreeThree.ShiftOne.extend
#print axioms TreeThree.ShiftOne.extend
#check TreeThree.ShiftOne.step
#print axioms TreeThree.ShiftOne.step
#print axioms TreeThree.ShiftPhase.capital
#check TreeThree.ShiftPhase.phase
#print axioms TreeThree.ShiftPhase.phase
#print axioms TreeThree.ShiftPhase.full
#print axioms TreeThree.ShiftPhase.amplify
#print axioms TreeThree.ShiftPhase.amplified
#print axioms TreeThree.ShiftPhase.exponential
#print axioms TreeThree.ShiftBounds.full
#check TreeThree.ShiftBounds.amplified
#print axioms TreeThree.ShiftBounds.amplified
#print axioms TreeThree.ShiftBounds.exponential
#print axioms TreeThree.ShiftBounds.winner
#print axioms TreeThree.ShiftBounds.bound8
#print axioms TreeThree.ShiftBounds.bound7
#print axioms TreeThree.ShiftBounds.exp7
#print axioms TreeThree.ShiftBounds.score9
#print axioms TreeThree.ShiftBounds.jumpMany
#check TreeThree.ShiftBounds.jumpBinary
#print axioms TreeThree.ShiftBounds.jumpBinary
#check TreeThree.ShiftBounds.jump
#print axioms TreeThree.ShiftBounds.jump

-- Invert a full endgame for each four extra turns
#print axioms TreeThree.CapPeel.step
#print axioms TreeThree.CapPeel.twice
#print axioms TreeThree.CapPeel.shifted
#check TreeThree.CapPeel.raw
#print axioms TreeThree.CapPeel.raw
#print axioms TreeThree.CapPeel.credit_le
#print axioms TreeThree.CapIter.inverse
#print axioms TreeThree.CapIter.recover
#print axioms TreeThree.CapIter.paid
#print axioms TreeThree.CapIter.diagonalMono
#print axioms TreeThree.CapIter.diagonalUp
#print axioms TreeThree.CapIter.jump
#check TreeThree.CapIter.compare
#print axioms TreeThree.CapIter.compare
#print axioms TreeThree.CapIter.twice
#print axioms TreeThree.CapWindow.reserve
#print axioms TreeThree.CapWindow.phases
#check TreeThree.CapWindow.interval
#print axioms TreeThree.CapWindow.interval
#print axioms TreeThree.CapWindow.reduced
#print axioms TreeThree.CapHeight.ready
#print axioms TreeThree.CapHeight.small
#print axioms TreeThree.CapHeight.six
#print axioms TreeThree.CapHeight.height
#print axioms TreeThree.CapHeight.eight
#print axioms TreeThree.CapHeight.plenty
#print axioms TreeThree.HighInsert.onePatch
#print axioms TreeThree.HighInsert.branchCase
#print axioms TreeThree.HighInsert.leavesCase
#print axioms TreeThree.HighInsert.patches
#print axioms TreeThree.HighInsert.binaryRoom
#print axioms TreeThree.HighInsert.highBlock
#print axioms TreeThree.HighInsert.saturated
#print axioms TreeThree.HighInsert.moreHigh
#print axioms TreeThree.HighInsert.tripleLeaf
#print axioms TreeThree.HighInsert.tripleBranch
#print axioms TreeThree.HighInsert.triplePatches
#print axioms TreeThree.HighInsert.fullRoom
#print axioms TreeThree.HighInsert.tripleBlock
#check TreeThree.HighInsert.tripleHigh
#print axioms TreeThree.HighInsert.tripleHigh

-- Upper endpoint after the sequence of inversions
#print axioms TreeThree.HighInsert.discardLeaf
#print axioms TreeThree.HighInsert.extraBlock
#check TreeThree.HighInsert.extraHigh
#print axioms TreeThree.HighInsert.extraHigh
#print axioms TreeThree.CapFinal.firstStage
#print axioms TreeThree.CapFinal.secondStage
#print axioms TreeThree.CapFinal.gain
#check TreeThree.CapFinal.phases
#print axioms TreeThree.CapFinal.phases
#print axioms TreeThree.CapFinal.upper
#check TreeThree.CapFinal.interval
#print axioms TreeThree.CapFinal.interval

-- Variable-depth replays and four successive tower diagonals
#print axioms TreeThree.Hyper.gateLimited
#print axioms TreeThree.Hyper.stopLimited
#print axioms TreeThree.Hyper.toGate
#print axioms TreeThree.Hyper.gateStop
#print axioms TreeThree.Hyper.toStop
#print axioms TreeThree.Hyper.initial
#print axioms TreeThree.Hyper.gateAvoid
#print axioms TreeThree.Hyper.stopAvoid
#print axioms TreeThree.Hyper.gateAllowed
#print axioms TreeThree.Hyper.stopAllowed
#print axioms TreeThree.Hyper.move
#print axioms TreeThree.Hyper.noSelf
#print axioms TreeThree.Hyper.outer
#print axioms TreeThree.Hyper.store
#print axioms TreeThree.Hyper.cheapWide
#print axioms TreeThree.Hyper.cheap
#print axioms TreeThree.Hyper.roomy
#print axioms TreeThree.Hyper.smallTax
#print axioms TreeThree.Hyper.atSeed
#print axioms TreeThree.Hyper.scalable
#print axioms TreeThree.Hyper.seedCap
#print axioms TreeThree.Hyper.seedPos
#print axioms TreeThree.Hyper.bigFee
#print axioms TreeThree.Hyper.strong
#print axioms TreeThree.Hyper.seedRich
#print axioms TreeThree.Hyper.richUp
#print axioms TreeThree.Hyper.fast
#print axioms TreeThree.Hyper.advances
#print axioms TreeThree.Hyper.sound
#print axioms TreeThree.Hyper.eqRow
#print axioms TreeThree.Hyper.eqFamily
#print axioms TreeThree.Hyper.eqSuper
#print axioms TreeThree.Hyper.gainFast
#print axioms TreeThree.Hyper.higher
#print axioms TreeThree.Hyper.compare
#print axioms TreeThree.Hyper.superFast
#print axioms TreeThree.Hyper.superOffset
#print axioms TreeThree.Hyper.margin
#print axioms TreeThree.Hyper.first
#print axioms TreeThree.Hyper.restrict
#print axioms TreeThree.Hyper.promote
#check TreeThree.Hyper.realize
#print axioms TreeThree.Hyper.realize
#check TreeThree.Hyper.global
#print axioms TreeThree.Hyper.global
#print axioms TreeThree.HyperCompare.thirdMargin
#print axioms TreeThree.HyperCompare.third
#print axioms TreeThree.HyperCompare.promote
#print axioms TreeThree.HyperCompare.monotone
#print axioms TreeThree.HyperCompare.creditLarge
#print axioms TreeThree.HyperCompare.thirdOffset
#print axioms TreeThree.HyperCompare.beatsThird
#print axioms TreeThree.HyperCompare.wider
#print axioms TreeThree.HyperCompare.wide
#print axioms TreeThree.HyperCompare.wideOffset
#print axioms TreeThree.HyperCompare.capacity
#print axioms TreeThree.HyperCompare.steps
#print axioms TreeThree.HyperCompare.variableDepth
#print axioms TreeThree.HyperCompare.spreadBound
#print axioms TreeThree.HyperCompare.firstSpread
#print axioms TreeThree.HyperCompare.twice
#print axioms TreeThree.HyperCompare.spend
#check TreeThree.HyperCompare.spreadTo
#print axioms TreeThree.HyperCompare.spreadTo
#print axioms TreeThree.HyperBound.price
#print axioms TreeThree.HyperBound.fits
#print axioms TreeThree.HyperBound.play
#print axioms TreeThree.HyperBound.bothAt
#check TreeThree.HyperBound.lowerAt
#print axioms TreeThree.HyperBound.lowerAt
#print axioms TreeThree.HyperBound.both
#print axioms TreeThree.HyperBound.colour
#print axioms TreeThree.HyperBound.lower
#check TreeThree.HyperBound.comparison
#print axioms TreeThree.HyperBound.comparison
#print axioms TreeThree.HyperBound.gap
#print axioms TreeThree.HyperBound.large
#print axioms TreeThree.HyperWindow.gainW
#print axioms TreeThree.HyperWindow.reserve
#print axioms TreeThree.HyperWindow.gainV
#print axioms TreeThree.HyperWindow.noncomb
#print axioms TreeThree.HyperWindow.previous
#print axioms TreeThree.HyperWindow.prior
#print axioms TreeThree.HyperWindow.previousAtV
#print axioms TreeThree.HyperWindow.initial
#print axioms TreeThree.HyperWindow.nextBudget
#print axioms TreeThree.HyperWindow.project
#print axioms TreeThree.HyperWindow.iterateBound
#print axioms TreeThree.HyperWindow.many
#print axioms TreeThree.HyperWindow.rounds
#print axioms TreeThree.HyperBridge.oldBinary
#print axioms TreeThree.HyperBridge.priorBudget
#print axioms TreeThree.HyperBridge.scoreWeak
#print axioms TreeThree.HyperBridge.single
#print axioms TreeThree.HyperBridge.covers
#print axioms TreeThree.HyperCycles.tierMono
#print axioms TreeThree.HyperCycles.start
#print axioms TreeThree.HyperCycles.cap
#print axioms TreeThree.HyperCycles.next
#print axioms TreeThree.HyperCycles.space
#check TreeThree.HyperCycles.climbsSix
#print axioms TreeThree.HyperCycles.climbsSix
#print axioms TreeThree.HyperCycles.climbs
#print axioms TreeThree.HyperFinal.rise
#print axioms TreeThree.HyperFinal.step
#print axioms TreeThree.HyperFinal.move
#print axioms TreeThree.HyperFinal.repeatThird
#print axioms TreeThree.HyperFinal.room
#print axioms TreeThree.HyperFinal.spread
#check TreeThree.HyperFinal.direct
#print axioms TreeThree.HyperFinal.direct
#print axioms TreeThree.HyperFinal.projection
#print axioms TreeThree.HyperFinal.secondBound
#print axioms TreeThree.HyperFinal.many
#check TreeThree.HyperFinal.interval
#print axioms TreeThree.HyperFinal.interval

-- Forced eighth move and strict comparisons after either opening
#print axioms TreeThree.MixedLow.dive
#print axioms TreeThree.EightChain.replay
#print axioms TreeThree.EightChain.improve
#print axioms TreeThree.EightChain.margin
#print axioms TreeThree.EightChain.skip
#print axioms TreeThree.EightChain.clear
#print axioms TreeThree.EightChain.blueMatch
#print axioms TreeThree.EightChain.blueNotPure
#print axioms TreeThree.EightChain.blueDelete
#print axioms TreeThree.EightChain.runsLe
#print axioms TreeThree.EightChain.blueReflect
#print axioms TreeThree.EightChain.lowBlue
#print axioms TreeThree.EightChain.blueAvoid
#print axioms TreeThree.EightChain.blueValid
#print axioms TreeThree.EightChain.costArm
#print axioms TreeThree.EightChain.plainSize
#print axioms TreeThree.EightChain.runSize
#print axioms TreeThree.EightChain.blueSize
#print axioms TreeThree.EightChain.classify
#print axioms TreeThree.EightChain.oneBlue
#print axioms TreeThree.EightChain.oneMany
#print axioms TreeThree.EightChain.plusPure
#print axioms TreeThree.EightChain.reflect
#print axioms TreeThree.EightChain.fee
#print axioms TreeThree.EightChain.valid
#print axioms TreeThree.EightChain.safe
#print axioms TreeThree.EightChain.safeFree
#print axioms TreeThree.EightChain.safePure
#print axioms TreeThree.EightChain.forkClear
#print axioms TreeThree.EightChain.splitValid
#print axioms TreeThree.EightChain.oneEnter
#print axioms TreeThree.EightChain.oneMatch
#print axioms TreeThree.EightChain.manyNotBlue
#print axioms TreeThree.EightChain.manyNotFew
#print axioms TreeThree.EightChain.emptySub
#print axioms TreeThree.EightChain.emptyClear
#print axioms TreeThree.EightChain.plusSize
#print axioms TreeThree.EightChain.plusClear
#print axioms TreeThree.EightChain.plusSub
#print axioms TreeThree.EightChain.plusReflect
#print axioms TreeThree.EightChain.plusStem
#print axioms TreeThree.EightClocks.full
#print axioms TreeThree.EightClocks.chains
#print axioms TreeThree.EightClocks.stars
#print axioms TreeThree.EightClocks.ready
#print axioms TreeThree.EightClocks.remaining
#print axioms TreeThree.EightClocks.clock
#print axioms TreeThree.EightClocks.split
#print axioms TreeThree.EightClocks.colour
#print axioms TreeThree.EightClocks.allIff
#print axioms TreeThree.EightClocks.wins
#print axioms TreeThree.EightClocks.endpoints
#print axioms TreeThree.EightClocks.tree
#print axioms TreeThree.EightClocks.sameWinners
#print axioms TreeThree.EightClocks.compare
#print axioms TreeThree.EightClocks.tie
#print axioms TreeThree.EightClocks.localStrict
#print axioms TreeThree.EightClocks.winsIff
#print axioms TreeThree.EightClocks.loser
#print axioms TreeThree.EightClocks.strict
#print axioms TreeThree.EightCover.small
#print axioms TreeThree.EightCover.noBack
#print axioms TreeThree.EightCover.cover
#check TreeThree.EightFinal.single
#print axioms TreeThree.EightFinal.single
#print axioms TreeThree.EightFinal.forced
#check TreeThree.EightFinal.three
#print axioms TreeThree.EightFinal.three
#check TreeThree.EightFinal.margin
#print axioms TreeThree.EightFinal.margin
#check TreeThree.EightFinal.endpoints
#print axioms TreeThree.EightFinal.endpoints
#check TreeThree.EightFinal.tree
#print axioms TreeThree.EightFinal.tree
#check TreeThree.EightFinal.compare
#print axioms TreeThree.EightFinal.compare
#print axioms TreeThree.EightFinal.tie
#print axioms TreeThree.EightFinal.allIff
#print axioms TreeThree.EightFinal.winsIff
#check TreeThree.EightFinal.strict
#print axioms TreeThree.EightFinal.strict
#print axioms TreeThree.EightFinal.completionIff
#check TreeThree.EightFinal.attained
#print axioms TreeThree.EightFinal.attained
#check TreeThree.EightFinal.realized
#print axioms TreeThree.EightFinal.realized
#print axioms TreeThree.EightFour.classify
#print axioms TreeThree.EightFour.replay
#print axioms TreeThree.EightFour.margin
#print axioms TreeThree.EightFour.skip
#print axioms TreeThree.EightFour.pairSize
#print axioms TreeThree.EightFour.wrapSize
#print axioms TreeThree.EightFour.tagIn
#print axioms TreeThree.EightFour.wrapClean
#print axioms TreeThree.EightFour.wrapBlue
#print axioms TreeThree.EightFour.wrapOrder
#print axioms TreeThree.EightFour.twoSize
#print axioms TreeThree.EightFour.pairStem
#print axioms TreeThree.EightFour.twoStem
#print axioms TreeThree.EightFour.pairMono
#print axioms TreeThree.EightFour.twoCompare
#print axioms TreeThree.EightFour.pairToTwo
#print axioms TreeThree.EightFour.noPair
#print axioms TreeThree.EightFour.pairValid
#print axioms TreeThree.EightFour.lowClean
#print axioms TreeThree.EightFour.lowValid
#print axioms TreeThree.EightFour.reflect
#print axioms TreeThree.EightFour.fee
#print axioms TreeThree.EightFour.valid
#print axioms TreeThree.EightFour.separate
#print axioms TreeThree.EightFour.lowToMany
#print axioms TreeThree.EightFour.lowToOne
#print axioms TreeThree.Eight.Frame.hasK
#print axioms TreeThree.Eight.Frame.contains
#print axioms TreeThree.Eight.Frame.large
#print axioms TreeThree.Eight.Frame.blue
#print axioms TreeThree.Eight.Frame.size
#print axioms TreeThree.Eight.Frame.avoid
#print axioms TreeThree.Eight.Frame.root
#print axioms TreeThree.Eight.Frame.descent
#print axioms TreeThree.Eight.Frame.reflect
#print axioms TreeThree.EightGreen.replay
#print axioms TreeThree.EightGreen.separate
#print axioms TreeThree.EightGreen.avoid
#print axioms TreeThree.EightGreen.improve
#print axioms TreeThree.EightGreen.margin
#print axioms TreeThree.EightGreen.skip
#print axioms TreeThree.EightGreen.few
#print axioms TreeThree.EightGreen.strict
#print axioms TreeThree.EightGreen.armLimit
#print axioms TreeThree.EightGreen.replace
#print axioms TreeThree.EightGreen.classify
#print axioms TreeThree.EightGreen.valid
#print axioms TreeThree.EightGreen.fee
#print axioms TreeThree.EightGreen.shortMatch
#print axioms TreeThree.EightGreen.greenArms
#print axioms TreeThree.EightGreen.noTag
#print axioms TreeThree.EightGreen.drop
#print axioms TreeThree.EightGreen.toTag
#print axioms TreeThree.EightGreen.reflect
#print axioms TreeThree.EightGreen.plainValid
#print axioms TreeThree.EightGreen.bare
#print axioms TreeThree.Eight.classify
#print axioms TreeThree.Eight.down
#print axioms TreeThree.Eight.packed
#print axioms TreeThree.Eight.eligible
#print axioms TreeThree.Eight.tiny
#print axioms TreeThree.Eight.divePair
#print axioms TreeThree.Eight.tooBig
#print axioms TreeThree.Eight.reach
#print axioms TreeThree.Eight.tagged
#print axioms TreeThree.Eight.fee
#print axioms TreeThree.Eight.separate
#print axioms TreeThree.Eight.reflect
#print axioms TreeThree.Eight.replay
#print axioms TreeThree.Eight.gain
#check TreeThree.Eight.margin
#print axioms TreeThree.Eight.margin
#print axioms TreeThree.Eight.skip
#print axioms TreeThree.Eight.size
#print axioms TreeThree.Eight.plain
#print axioms TreeThree.Eight.blue
#print axioms TreeThree.Eight.green
#print axioms TreeThree.Eight.stem
#print axioms TreeThree.Eight.cleanB
#print axioms TreeThree.Eight.cleanBG
#print axioms TreeThree.Eight.valid
#print axioms TreeThree.Eight.distinct
#print axioms TreeThree.Eight.classifyEight
#print axioms TreeThree.Eight.rest
#check TreeThree.Eight.eighth
#print axioms TreeThree.Eight.eighth
#print axioms TreeThree.Eight.row
#print axioms TreeThree.Eight.forced
#print axioms TreeThree.Eight.three
#print axioms TreeThree.Eight.Multi.cover
#print axioms TreeThree.Eight.Multi.stem
#print axioms TreeThree.Eight.Multi.greenClean
#print axioms TreeThree.Eight.Multi.clean
#print axioms TreeThree.Eight.Multi.marked
#print axioms TreeThree.Eight.Multi.blue
#print axioms TreeThree.Eight.Multi.avoid
#print axioms TreeThree.Eight.Multi.bunchSize
#print axioms TreeThree.Eight.Multi.size
#print axioms TreeThree.Eight.Multi.reach
#print axioms TreeThree.Eight.Multi.reflect
#print axioms TreeThree.EightPrefix.length
#print axioms TreeThree.EightPrefix.valid
#print axioms TreeThree.EightPrefix.mark
#print axioms TreeThree.EightPrefix.low
#print axioms TreeThree.EightPrefix.root
#print axioms TreeThree.EightPrefix.pair
#print axioms TreeThree.EightPrefix.single
#print axioms TreeThree.EightPrefix.side
#print axioms TreeThree.EightPrefix.play
#print axioms TreeThree.Eight.Slot.blue
#print axioms TreeThree.Eight.Slot.good
#print axioms TreeThree.Eight.Slot.extraSize
#print axioms TreeThree.Eight.Slot.min
#print axioms TreeThree.Eight.Slot.fee
#print axioms TreeThree.Eight.Slot.free
#print axioms TreeThree.Eight.Slot.noNormal
#print axioms TreeThree.Eight.Slot.limit
#print axioms TreeThree.Eight.Slot.extraMark
#print axioms TreeThree.Eight.Slot.reflect
#print axioms TreeThree.EightTime.existsFirst
#print axioms TreeThree.EightTime.prependSeven
#print axioms TreeThree.EightTime.attach
#print axioms TreeThree.EightTime.marked
#print axioms TreeThree.EightTime.notSeven
#print axioms TreeThree.EightTime.first

-- Losing eighth moves and constraints on turn nine
#print axioms TreeThree.ShiftPhase.separate
#print axioms TreeThree.EightFund.tag
#print axioms TreeThree.EightFund.allowed
#print axioms TreeThree.EightFund.capital
#print axioms TreeThree.PureJump.stages
#check TreeThree.PureJump.jump
#print axioms TreeThree.PureJump.jump
#print axioms TreeThree.EightLoss.factor
#print axioms TreeThree.EightLoss.amplify
#check TreeThree.EightLoss.margin
#print axioms TreeThree.EightLoss.margin
#check TreeThree.EightLoss.separation
#print axioms TreeThree.EightLoss.separation
#print axioms TreeThree.NineTime.maximal
#print axioms TreeThree.NineTime.existsFirst
#print axioms TreeThree.NineTime.prependEight
#print axioms TreeThree.NineTime.marked
#print axioms TreeThree.NineTime.few
#print axioms TreeThree.NineTime.blue
#print axioms TreeThree.NineTime.pure
#print axioms TreeThree.NineTime.extend
#check TreeThree.NineTime.first
#print axioms TreeThree.NineTime.first
#print axioms TreeThree.NineTime.forced
#check TreeThree.NineTime.three
#print axioms TreeThree.NineTime.three

-- The green side game and a variable number of tower diagonals
#print axioms TreeThree.T5Wide.avoiding
#print axioms TreeThree.T5Wide.clean
#print axioms TreeThree.WidePure.size
#print axioms TreeThree.WidePure.only
#print axioms TreeThree.WidePure.green
#print axioms TreeThree.WidePure.free
#print axioms TreeThree.WidePure.reflect
#print axioms TreeThree.WidePure.noWrap
#print axioms TreeThree.WidePure.separate
#print axioms TreeThree.WidePure.image
#print axioms TreeThree.WidePure.full
#check TreeThree.WidePure.wide
#print axioms TreeThree.WidePure.wide
#print axioms TreeThree.PureBudget.reserve
#print axioms TreeThree.PureBudget.creditPlus
#print axioms TreeThree.PureBudget.steps
#print axioms TreeThree.PureBudget.seed
#print axioms TreeThree.PureBudget.budget
#print axioms TreeThree.PureBudget.paid
#print axioms TreeThree.PureGrowth.growWeak
#print axioms TreeThree.PureGrowth.repeatGrow
#print axioms TreeThree.PureGrowth.growthAt
#print axioms TreeThree.PureGrowth.growth2
#print axioms TreeThree.PureLevels.grows
#print axioms TreeThree.PureLevels.mono
#print axioms TreeThree.PureLevels.identify
#check TreeThree.PureLevels.reach
#print axioms TreeThree.PureLevels.reach
#print axioms TreeThree.PureFinal.room
#print axioms TreeThree.PureFinal.loaded
#print axioms TreeThree.PureFinal.extraTurns
#print axioms TreeThree.PureFinal.both
#print axioms TreeThree.PureFinal.colour
#print axioms TreeThree.PureFinal.direct
#check TreeThree.PureFinal.distance
#print axioms TreeThree.PureFinal.distance
#print axioms TreeThree.PureFinal.large
#print axioms TreeThree.PureFinal.projection
#check TreeThree.PureFinal.interval
#print axioms TreeThree.PureFinal.interval
#check TreeThree.PureFinal.fixed
#print axioms TreeThree.PureFinal.fixed

-- Turn nine, the complete list and four strict comparisons
#print axioms TreeThree.NineCover.size
#print axioms TreeThree.NineCover.valid
#print axioms TreeThree.NineCover.cover
#print axioms TreeThree.NinePrefix.valid
#print axioms TreeThree.NinePrefix.play
#print axioms TreeThree.NinePrefix.pair
#print axioms TreeThree.NinePrefix.two
#print axioms TreeThree.Nine.Pack.clean
#print axioms TreeThree.Nine.Pack.avoid
#print axioms TreeThree.Nine.Pack.size
#print axioms TreeThree.Nine.Pack.blue
#print axioms TreeThree.Nine.Pack.reflect
#print axioms TreeThree.Nine.Pack.reach
#print axioms TreeThree.Nine.make
#print axioms TreeThree.Nine.classify
#print axioms TreeThree.Nine.valid
#print axioms TreeThree.Nine.fee
#print axioms TreeThree.Nine.reflect
#print axioms TreeThree.Nine.replay
#check TreeThree.Nine.margin
#print axioms TreeThree.Nine.margin
#print axioms TreeThree.Nine.skip
#print axioms TreeThree.Nine.skipOne
#print axioms TreeThree.NinePurePrefix.valid
#print axioms TreeThree.NinePurePrefix.two
#print axioms TreeThree.NinePurePrefix.play
#print axioms TreeThree.NineMix.packageClean
#print axioms TreeThree.NineMix.packageOrder
#print axioms TreeThree.NineMix.lowPackage
#print axioms TreeThree.NineMix.bluePackage
#print axioms TreeThree.NineMix.reduce
#print axioms TreeThree.NineMix.blueMatch
#print axioms TreeThree.NineMix.blueEnter
#print axioms TreeThree.NineMix.blueMiss
#print axioms TreeThree.NineMix.blueReflect
#print axioms TreeThree.NineMix.classify
#print axioms TreeThree.NineMix.fee
#print axioms TreeThree.NineMix.reflect
#print axioms TreeThree.NineMix.replay
#check TreeThree.NineMix.margin
#print axioms TreeThree.NineMix.margin
#print axioms TreeThree.NineMix.skip
#print axioms TreeThree.NineMix.five
#print axioms TreeThree.NineTriple.classify
#print axioms TreeThree.NineTriple.reflect
#print axioms TreeThree.NineTriple.replay
#check TreeThree.NineTriple.improve
#print axioms TreeThree.NineTriple.improve
#print axioms TreeThree.NineTriple.skip
#print axioms TreeThree.NineQuad.tripleClear
#print axioms TreeThree.NineQuad.tripleSize
#print axioms TreeThree.NineQuad.tripleOne
#print axioms TreeThree.NineQuad.tripleLeaf
#print axioms TreeThree.NineQuad.tripleOrder
#print axioms TreeThree.NineQuad.classify
#print axioms TreeThree.NineQuad.fee
#print axioms TreeThree.NineQuad.reflect
#print axioms TreeThree.NineQuad.replay
#check TreeThree.NineQuad.improve
#print axioms TreeThree.NineQuad.improve
#print axioms TreeThree.NineQuad.margin
#print axioms TreeThree.NineQuad.skip

-- Both nine-turn openings attain the optimum
#check TreeThree.Nine.gap
#print axioms TreeThree.Nine.gap
#print axioms TreeThree.Nine.first
#print axioms TreeThree.Nine.ninth
#check TreeThree.Nine.three
#print axioms TreeThree.Nine.three
#print axioms TreeThree.NineClocks.split
#print axioms TreeThree.NineClocks.wins
#print axioms TreeThree.NineClocks.endpoints
#print axioms TreeThree.NineClocks.allIff
#print axioms TreeThree.NineClocks.tie
#print axioms TreeThree.NineClocks.completionIff
#print axioms TreeThree.NineClocks.realized
#print axioms TreeThree.TwinRows.inside
#print axioms TreeThree.TwinRows.lowValid
#print axioms TreeThree.TwinRows.reflect
#print axioms TreeThree.TwinRows.replay
#check TreeThree.TwinRows.outside
#print axioms TreeThree.TwinRows.outside
#print axioms TreeThree.TwinSorted.extendsSafe
#print axioms TreeThree.TwinSorted.sorted
#print axioms TreeThree.TwinSorted.join
#print axioms TreeThree.TwinSorted.transport
#print axioms TreeThree.Twin.blue
#print axioms TreeThree.Twin.clean
#print axioms TreeThree.Twin.fee
#print axioms TreeThree.Twin.reflect
#print axioms TreeThree.Twin.padLen
#print axioms TreeThree.Twin.padClean
#print axioms TreeThree.Twin.padBlue
#print axioms TreeThree.Twin.padSep
#print axioms TreeThree.Twin.padLegal
#print axioms TreeThree.Twin.lowClean
#print axioms TreeThree.Twin.classify
#print axioms TreeThree.Twin.replay
#print axioms TreeThree.Twin.padded
#check TreeThree.Twin.affordable
#print axioms TreeThree.Twin.affordable
#check TreeThree.Twin.split
#print axioms TreeThree.Twin.split
#check TreeThree.Twin.equal
#print axioms TreeThree.Twin.equal
#check TreeThree.Twin.sorted
#print axioms TreeThree.Twin.sorted
#check TreeThree.Twin.transport
#print axioms TreeThree.Twin.transport
#check TreeThree.Twin.tie
#print axioms TreeThree.Twin.tie
#check TreeThree.Twin.fourth
#print axioms TreeThree.Twin.fourth
#check TreeThree.Twin.realized
#print axioms TreeThree.Twin.realized
#check TreeThree.Twin.endpoints
#print axioms TreeThree.Twin.endpoints
#check TreeThree.Twin.formula
#print axioms TreeThree.Twin.formula

-- An extra move in the four-label upper estimate
#print axioms TreeThree.UpperGhost.hitIsTip
#print axioms TreeThree.UpperGhost.noGreenHit
#print axioms TreeThree.UpperGhost.early
#print axioms TreeThree.UpperGhost.realRoom
#print axioms TreeThree.UpperGhost.maxRoom
#check TreeThree.UpperGhost.middle
#print axioms TreeThree.UpperGhost.middle
#print axioms TreeThree.UpperGhost.upper
#print axioms TreeThree.UpperGhost.rounding
#print axioms TreeThree.UpperGhost.margin
#print axioms TreeThree.UpperGhost.count
#check TreeThree.UpperGhost.gap
#print axioms TreeThree.UpperGhost.gap
#print axioms TreeThree.UpperGhost.strict
#print axioms TreeThree.UpperGhost.jump
#print axioms TreeThree.UpperGhost.roundedJump
#check TreeThree.Twin.interval
#print axioms TreeThree.Twin.interval

-- Project both longer plays and repeated upper inversions
#print axioms TreeThree.WidthBoost.endgame
#print axioms TreeThree.WidthBoost.pureClock
#print axioms TreeThree.WidthBoost.recorded
#print axioms TreeThree.WidthBoost.exactFloor
#check TreeThree.WidthBoost.equality
#print axioms TreeThree.WidthBoost.equality
#print axioms TreeThree.WidthBoost.reach
#print axioms TreeThree.WidthBoost.global
#print axioms TreeThree.WidthBoost.seed
#print axioms TreeThree.WidthBoost.reserve
#print axioms TreeThree.WidthBoost.depth
#print axioms TreeThree.WidthBoost.firstBlock
#print axioms TreeThree.WidthBoost.fee
#print axioms TreeThree.WidthBoost.availableTurns
#print axioms TreeThree.WidthBoost.secondBlock
#print axioms TreeThree.WidthBoost.loaded
#print axioms TreeThree.WidthBoost.marginAt
#print axioms TreeThree.WidthBoost.margin
#print axioms TreeThree.WidthBoost.gap
#print axioms TreeThree.WidthBoost.rowTwo
#print axioms TreeThree.WidthBoost.triples
#print axioms TreeThree.WidthBoost.tripleStart
#print axioms TreeThree.WidthBoost.pairs
#print axioms TreeThree.WidthBoost.ample
#print axioms TreeThree.WidthBoost.roll
#print axioms TreeThree.WidthBoost.many
#print axioms TreeThree.UpperShift.forest
#print axioms TreeThree.UpperShift.grant
#print axioms TreeThree.UpperShift.realRoom
#print axioms TreeThree.UpperShift.warmLeg
#print axioms TreeThree.UpperShift.protect
#print axioms TreeThree.UpperShift.reflect
#print axioms TreeThree.UpperShift.shorten
#print axioms TreeThree.UpperShift.funded
#print axioms TreeThree.UpperShift.blocks
#print axioms TreeThree.UpperShift.paid
#print axioms TreeThree.UpperShift.more
#print axioms TreeThree.UpperShift.huge
#print axioms TreeThree.UpperShift.room
#print axioms TreeThree.UpperShift.scale
#print axioms TreeThree.UpperShift.projected
#check TreeThree.UpperShift.gap
#print axioms TreeThree.UpperShift.gap
#print axioms TreeThree.UpperIter.step
#print axioms TreeThree.UpperIter.history
#print axioms TreeThree.UpperIter.recover
#print axioms TreeThree.UpperIter.recoverMany
#print axioms TreeThree.UpperIter.bound
#print axioms TreeThree.UpperIter.round
#print axioms TreeThree.UpperIter.separation
#print axioms TreeThree.UpperIter.distance
#print axioms TreeThree.UpperIter.budget
#print axioms TreeThree.UpperIter.enclosure
#check TreeThree.UpperIter.gap
#print axioms TreeThree.UpperIter.gap
#print axioms TreeThree.UpperIter.improvement
#print axioms TreeThree.Repeated.initial
#print axioms TreeThree.Repeated.large
#print axioms TreeThree.Repeated.enough
#print axioms TreeThree.Repeated.advance
#print axioms TreeThree.Repeated.follow
#print axioms TreeThree.Repeated.improve
#print axioms TreeThree.Repeated.floor
#print axioms TreeThree.Repeated.lowerBound
#print axioms TreeThree.Repeated.ceiling
#print axioms TreeThree.Repeated.fixedGap
#print axioms TreeThree.Repeated.upperGap
#print axioms TreeThree.Repeated.diagonalGap
#check TreeThree.Repeated.interval
#print axioms TreeThree.Repeated.interval
#check TreeThree.Repeated.arithmetic
#print axioms TreeThree.Repeated.arithmetic
#check TreeThree.Repeated.comparison
#print axioms TreeThree.Repeated.comparison

-- Three marked phases and two copies of the same continuation
#print axioms TreeThree.MarkedNext.testSize
#print axioms TreeThree.MarkedNext.simpleCases
#print axioms TreeThree.MarkedNext.Piece.reflect
#print axioms TreeThree.MarkedNext.replay
#print axioms TreeThree.MarkedNext.padded
#print axioms TreeThree.MarkedNext.affordable
#print axioms TreeThree.MarkedNext.split
#print axioms TreeThree.MarkedNext.sorted
#print axioms TreeThree.MarkedNext.first
#print axioms TreeThree.MarkedNext.duoValid
#print axioms TreeThree.MarkedNext.wideValid
#print axioms TreeThree.MarkedNext.duoCases
#print axioms TreeThree.MarkedNext.Item.reflect
#print axioms TreeThree.MarkedNext.replayDouble
#print axioms TreeThree.MarkedNext.funded
#print axioms TreeThree.MarkedNext.early
#print axioms TreeThree.MarkedNext.widthAffordable
#print axioms TreeThree.MarkedNext.wideCases
#print axioms TreeThree.MarkedNext.splitWide
#print axioms TreeThree.MarkedNext.sortedWide
#check TreeThree.MarkedNext.phases
#print axioms TreeThree.MarkedNext.phases
#print axioms TreeThree.MarkedNext.tenth
#print axioms TreeThree.SimplePhase.unpack
#print axioms TreeThree.SimplePhase.pack
#print axioms TreeThree.SimplePhase.exactAll
#check TreeThree.SimplePhase.optimal
#print axioms TreeThree.SimplePhase.optimal
#print axioms TreeThree.SimplePhase.realize
#print axioms TreeThree.OpenFormula.split
#print axioms TreeThree.SharedFinish.openRun
#print axioms TreeThree.SharedFinish.marked
#check TreeThree.SharedFinish.formula
#print axioms TreeThree.SharedFinish.formula
#print axioms TreeThree.SharedFinish.strict
#print axioms TreeThree.SharedFinish.same
#print axioms TreeThree.GreenForests.compare
#print axioms TreeThree.GreenForests.pack
#print axioms TreeThree.GreenForests.unpack
#print axioms TreeThree.GreenForests.spec
#check TreeThree.GreenForests.tenth
#print axioms TreeThree.GreenForests.tenth
#print axioms TreeThree.GreenForests.independent
#print axioms TreeThree.GreenForests.project
#print axioms TreeThree.GreenForests.replay
#print axioms TreeThree.TenOpening.forced
#print axioms TreeThree.TenOpening.first
#check TreeThree.TenOpening.three
#print axioms TreeThree.TenOpening.three
#print axioms TreeThree.TenOpening.doubleTie
#check TreeThree.TenOpening.forest
#print axioms TreeThree.TenOpening.forest

-- The forced tenth move and the remaining forest game
#print axioms TreeThree.Tenth.run
#print axioms TreeThree.Tenth.warm
#print axioms TreeThree.Tenth.denyTriple
#print axioms TreeThree.Tenth.noTall
#print axioms TreeThree.Tenth.Edge.classify
#print axioms TreeThree.Tenth.Edge.reflect
#print axioms TreeThree.Tenth.noEdges
#print axioms TreeThree.Tenth.Four.classify
#print axioms TreeThree.Tenth.Four.reflect
#print axioms TreeThree.Tenth.noFour
#print axioms TreeThree.Tenth.first
#print axioms TreeThree.Tenth.marked
#print axioms TreeThree.TenOpening.tenth
#check TreeThree.TenOpening.optimal
#print axioms TreeThree.TenOpening.optimal
#print axioms TreeThree.GreenForests.five
#print axioms TreeThree.GreenForests.lead
#print axioms TreeThree.GreenForests.remove
#print axioms TreeThree.GreenForests.residual
#check TreeThree.GreenForests.formula
#print axioms TreeThree.GreenForests.formula

-- Turn eleven and the compulsory one-colour block
#print axioms TreeThree.GreenStem.levels
#print axioms TreeThree.GreenStem.triples
#print axioms TreeThree.GreenStem.layerOrder
#check TreeThree.GreenStem.giroux
#print axioms TreeThree.GreenStem.giroux
#print axioms TreeThree.Eleven.singleQuad
#print axioms TreeThree.Eleven.warm
#print axioms TreeThree.Eleven.replayAt
#print axioms TreeThree.Eleven.replaySmall
#print axioms TreeThree.Eleven.early
#print axioms TreeThree.Eleven.wideLower
#print axioms TreeThree.Eleven.late
#print axioms TreeThree.Eleven.next
#print axioms TreeThree.Eleven.suffixRules
#print axioms TreeThree.Eleven.inside
#print axioms TreeThree.Eleven.expand
#print axioms TreeThree.Eleven.affordable
#print axioms TreeThree.Eleven.cut
#print axioms TreeThree.Eleven.highLength
#print axioms TreeThree.Eleven.wideLength
#check TreeThree.Eleven.forest
#print axioms TreeThree.Eleven.forest
#print axioms TreeThree.Eleven.sequence
#print axioms TreeThree.Eleven.targetSize
#print axioms TreeThree.Eleven.blocks
#check TreeThree.Eleven.optimal
#print axioms TreeThree.Eleven.optimal
#check TreeThree.Eleven.formula
#print axioms TreeThree.Eleven.formula
#print axioms TreeThree.QuadPhase.replay
#print axioms TreeThree.QuadPhase.padded
#print axioms TreeThree.QuadPhase.packQuad
#print axioms TreeThree.QuadPhase.unpackQuad
#print axioms TreeThree.QuadPhase.lengthQuad
#print axioms TreeThree.QuadPhase.twelve
#print axioms TreeThree.QuadPhase.packTriple
#print axioms TreeThree.QuadPhase.unpackTriple
#print axioms TreeThree.QuadPhase.spec
#print axioms TreeThree.QuadPhase.lengthTriple
#print axioms TreeThree.QuadPhase.shifted
#print axioms TreeThree.QuadPhase.optimal
#print axioms TreeThree.QuadPhase.forced

-- The first varying side is a star
#print axioms TreeThree.Young.rowReflect
#print axioms TreeThree.Young.colReflect
#print axioms TreeThree.Young.chart
#print axioms TreeThree.Young.pairLine
#print axioms TreeThree.Young.hooks
#print axioms TreeThree.Young.View.triple
#check TreeThree.Young.bound
#print axioms TreeThree.Young.bound
#print axioms TreeThree.StarFirst.starts
#print axioms TreeThree.StarFirst.broomForm
#print axioms TreeThree.StarFirst.Hook.order
#print axioms TreeThree.StarFirst.branchChart
#print axioms TreeThree.StarFirst.stemChart
#print axioms TreeThree.StarFirst.project
#print axioms TreeThree.StarFirst.nonstar
#print axioms TreeThree.Twelve.small
#print axioms TreeThree.Twelve.first
#check TreeThree.Twelve.weakFirst
#print axioms TreeThree.Twelve.weakFirst
#print axioms TreeThree.Twelve.choose
#print axioms TreeThree.Twelve.starts
#check TreeThree.Twelve.optimal
#print axioms TreeThree.Twelve.optimal

-- Exact weak tree(3) and the compulsory transition in uppercase TREE(3)
#print axioms TreeThree.WeakCount.charge
#print axioms TreeThree.WeakCount.lines
#print axioms TreeThree.WeakCount.plane
#print axioms TreeThree.WeakLayers.lines
#print axioms TreeThree.WeakLayers.lineFirst
#print axioms TreeThree.WeakLayers.oneFirst
#print axioms TreeThree.WeakLayers.zeroFirst
#print axioms TreeThree.WeakLayers.H9
#print axioms TreeThree.WeakLayers.H5
#print axioms TreeThree.WeakLayers.H8
#print axioms TreeThree.WeakLayers.H4
#print axioms TreeThree.WeakLayers.upper
#print axioms TreeThree.WeakLayers.nine
#print axioms TreeThree.WeakLayers.five
#print axioms TreeThree.WeakLayers.eight
#print axioms TreeThree.WeakLayers.four
#print axioms TreeThree.WeakLayers.ninePlain
#print axioms TreeThree.WeakLayers.eightPlain
#print axioms TreeThree.WeakRoot.lineFirst
#print axioms TreeThree.WeakRoot.pairFirst
#print axioms TreeThree.WeakRoot.upper
#print axioms TreeThree.WeakRoot.twelve
#print axioms TreeThree.WeakRoot.eight
#print axioms TreeThree.WeakRoot.fourteen
#print axioms TreeThree.WeakRoot.nine
#print axioms TreeThree.WeakRoot.thirteen
#print axioms TreeThree.WeakRoot.eleven
#print axioms TreeThree.WeakRoot.twentyThree
#print axioms TreeThree.WeakRoot.seven
#print axioms TreeThree.WeakRoot.eightThree
#print axioms TreeThree.WeakRoot.ten
#print axioms TreeThree.WeakRoot.twenty
#print axioms TreeThree.WeakTree.normalize
#print axioms TreeThree.WeakTree.doubleCase
#print axioms TreeThree.WeakTree.leftCase
#print axioms TreeThree.WeakTree.rightCase
#print axioms TreeThree.WeakTree.fifth
#print axioms TreeThree.WeakTree.sixth
#print axioms TreeThree.WeakTree.afterDouble
#print axioms TreeThree.WeakTree.afterLeft
#print axioms TreeThree.WeakTree.afterRight
#print axioms TreeThree.WeakStem.rootThree
#print axioms TreeThree.WeakStem.twoPlanes
#print axioms TreeThree.WeakStem.capped
#print axioms TreeThree.WeakStem.unrestricted
#check TreeThree.WeakStem.sharp
#print axioms TreeThree.WeakStem.sharp
#print axioms TreeThree.WeakPaths.extend
#print axioms TreeThree.WeakPaths.paired
#print axioms TreeThree.WeakPaths.one
#print axioms TreeThree.WeakPaths.three
#print axioms TreeThree.WeakPaths.withLine
#print axioms TreeThree.WeakShortPath.height
#print axioms TreeThree.WeakShortPath.five
#print axioms TreeThree.WeakShortPath.six
#print axioms TreeThree.WeakComb.parse
#print axioms TreeThree.WeakComb.oneThree
#print axioms TreeThree.WeakComb.twoThree
#print axioms TreeThree.WeakComb.afterOne
#print axioms TreeThree.WeakComb.before
#print axioms TreeThree.WeakComb.afterTwo
#print axioms TreeThree.WeakComb.bound
#print axioms TreeThree.WeakComb.comb
#print axioms TreeThree.WeakQS.project
#print axioms TreeThree.WeakQS.bound
#print axioms TreeThree.WeakQS.smallShape
#print axioms TreeThree.WeakQS.largeShape
#print axioms TreeThree.WeakQS.smallBound
#print axioms TreeThree.WeakQS.largeBound
#print axioms TreeThree.WeakQS.small
#print axioms TreeThree.WeakQS.large
#print axioms TreeThree.WeakChild.bound
#print axioms TreeThree.WeakFork.first
#print axioms TreeThree.WeakFork.second
#print axioms TreeThree.WeakExact.reduce
#print axioms TreeThree.WeakExact.sharpLeft
#print axioms TreeThree.WeakExact.sharpRight
#print axioms TreeThree.WeakExact.sharpDouble
#print axioms TreeThree.WeakExact.sixth
#print axioms TreeThree.WeakExact.fifth
#check TreeThree.WeakExact.upper
#print axioms TreeThree.WeakExact.upper
#check TreeThree.WeakExact.value
#print axioms TreeThree.WeakExact.value
#check TreeThree.WeakExact.maximum
#print axioms TreeThree.WeakExact.maximum
#print axioms TreeThree.WeakIndexed.iffEmb
#print axioms TreeThree.WeakIndexed.spectrum
#print axioms TreeThree.WeakIndexed.hasMax
#check TreeThree.WeakIndexed.three
#print axioms TreeThree.WeakIndexed.three
#print axioms TreeThree.WeakBlock.last
#print axioms TreeThree.WeakBlock.split
#print axioms TreeThree.WeakBlock.sizes
#check TreeThree.WeakBlock.jump
#print axioms TreeThree.WeakBlock.jump
#check TreeThree.WeakBlock.forest
#print axioms TreeThree.WeakBlock.forest
#check TreeThree.WeakBlock.formula
#print axioms TreeThree.WeakBlock.formula

-- Exact triple cuts and stronger total interval
#print axioms TreeThree.TrioPrune.reserve
#print axioms TreeThree.TrioPrune.reserveHalf
#print axioms TreeThree.TrioPrune.heavy
#print axioms TreeThree.TrioPrune.heavyHalf
#print axioms TreeThree.Trio.splitLow
#print axioms TreeThree.Trio.tooMany
#print axioms TreeThree.Trio.Row.reflect
#print axioms TreeThree.Trio.chooseRow
#print axioms TreeThree.Trio.Row.price
#print axioms TreeThree.Trio.frontMiss
#print axioms TreeThree.Trio.replayPair
#print axioms TreeThree.Trio.patch
#print axioms TreeThree.Trio.singleLength
#print axioms TreeThree.Trio.singleExtend
#print axioms TreeThree.Trio.singleLast
#print axioms TreeThree.Trio.pairReal
#print axioms TreeThree.Trio.pairExtend
#print axioms TreeThree.Trio.pairIff
#print axioms TreeThree.Trio.singleIff
#print axioms TreeThree.Trio.replaySingleAll
#print axioms TreeThree.Trio.replaySingle
#print axioms TreeThree.Trio.affordable
#check TreeThree.Trio.cut
#print axioms TreeThree.Trio.cut
#check TreeThree.Trio.cutPair
#print axioms TreeThree.Trio.cutPair
#check TreeThree.Trio.blocks
#print axioms TreeThree.Trio.blocks
#print axioms TreeThree.Trio.Span.ends
#print axioms TreeThree.Trio.thickSpec
#print axioms TreeThree.Trio.middleSpec
#print axioms TreeThree.Trio.thickEq
#print axioms TreeThree.Trio.middleEq
#check TreeThree.Trio.stages
#print axioms TreeThree.Trio.stages
#check TreeThree.Trio.length
#print axioms TreeThree.Trio.length
#print axioms TreeThree.Trio.forest
#check TreeThree.Trio.formula
#print axioms TreeThree.Trio.formula
#check TreeThree.Trio.sizes
#print axioms TreeThree.Trio.sizes
#print axioms TreeThree.Trio.middleSteps
#print axioms TreeThree.Trio.middleLower
#print axioms TreeThree.Trio.thickLower
#print axioms TreeThree.Trio.optimalPlay
#print axioms TreeThree.Trio.reserve
#print axioms TreeThree.Trio.roundFits
#print axioms TreeThree.Trio.pairLower
#print axioms TreeThree.Trio.singleLower
#print axioms TreeThree.Trio.room
#print axioms TreeThree.Trio.lowerBound
#print axioms TreeThree.Trio.improves
#print axioms TreeThree.Trio.across
#print axioms TreeThree.Trio.strict
#check TreeThree.Trio.comparison
#print axioms TreeThree.Trio.comparison
#check TreeThree.Trio.arithmetic
#print axioms TreeThree.Trio.arithmetic
#print axioms TreeThree.Trio.iterateFixed
#print axioms TreeThree.TwinRun.compare
#print axioms TreeThree.TwinRun.replay
#print axioms TreeThree.TwinRun.start
#print axioms TreeThree.TwinRun.gap
#print axioms TreeThree.TwinRun.growth
#print axioms TreeThree.TwinRun.finish
#check TreeThree.TwinRun.comparison
#print axioms TreeThree.TwinRun.comparison
#print axioms TreeThree.TwinRun.symbolic
#print axioms TreeThree.TwinRun.arithmetic
#print axioms TreeThree.NestedRun.markerOrder
#print axioms TreeThree.NestedRun.lengthOrder
#print axioms TreeThree.NestedRun.reflect
#print axioms TreeThree.NestedRun.replay
#print axioms TreeThree.NestedRun.start
#check TreeThree.NestedRun.comparison
#print axioms TreeThree.NestedRun.comparison
#print axioms TreeThree.NestedRun.symbolic
#print axioms TreeThree.NestedRun.arithmetic
#print axioms TreeThree.SelfPaid.start
#print axioms TreeThree.SelfPaid.fixed
#print axioms TreeThree.SelfPaid.front
#print axioms TreeThree.SelfPaid.size
#print axioms TreeThree.SelfPaid.replay
#print axioms TreeThree.SelfPaid.paidMore
#print axioms TreeThree.SelfPaid.paid
#print axioms TreeThree.SelfPaid.twice
#print axioms TreeThree.SelfPaid.diagonalGain
#print axioms TreeThree.SelfPaid.manyPaid
#print axioms TreeThree.SelfPaid.raised
#print axioms TreeThree.SelfPaid.constraint
#print axioms TreeThree.SelfPaid.exactGrid
#print axioms TreeThree.SelfPaid.upper
#print axioms TreeThree.SelfPaid.strict
#check TreeThree.SelfPaid.comparison
#print axioms TreeThree.SelfPaid.comparison
#check TreeThree.SelfPaid.arithmetic
#print axioms TreeThree.SelfPaid.arithmetic

-- Six compulsory blocks and stronger bounds on both sides
#print axioms TreeThree.TrioMore.split
#print axioms TreeThree.TrioMore.cutMiddle
#print axioms TreeThree.TrioMore.cutThick
#print axioms TreeThree.TrioMore.price
#print axioms TreeThree.TrioMore.shift
#print axioms TreeThree.TrioMore.lastLength
#print axioms TreeThree.TrioMore.largePairIff
#print axioms TreeThree.TrioMore.largeTripleIff
#print axioms TreeThree.TrioMore.pairEq
#print axioms TreeThree.TrioMore.tripleEq
#check TreeThree.TrioMore.thickLength
#print axioms TreeThree.TrioMore.thickLength
#check TreeThree.TrioMore.middleLength
#print axioms TreeThree.TrioMore.middleLength
#print axioms TreeThree.TrioMore.terminal
#print axioms TreeThree.TrioMore.middleSizes
#print axioms TreeThree.TrioMore.thickSizes
#check TreeThree.TrioMore.sizes
#print axioms TreeThree.TrioMore.sizes
#check TreeThree.TrioMore.tripleSpec
#print axioms TreeThree.TrioMore.tripleSpec
#check TreeThree.TrioMore.pairSpec
#print axioms TreeThree.TrioMore.pairSpec
#print axioms TreeThree.TrioMore.twoEq
#print axioms TreeThree.TrioMore.threeEq
#check TreeThree.TrioMore.length
#print axioms TreeThree.TrioMore.length
#check TreeThree.PhaseBudget.formula
#print axioms TreeThree.PhaseBudget.formula
#print axioms TreeThree.PhaseBudget.rise
#print axioms TreeThree.PhaseBudget.shift
#print axioms TreeThree.PhaseBudget.capacity
#print axioms TreeThree.PhaseBudget.wideFits
#print axioms TreeThree.PhaseBudget.route
#print axioms TreeThree.PhaseBudget.paid
#check TreeThree.PhaseBudget.comparison
#print axioms TreeThree.PhaseBudget.comparison
#check TreeThree.PhaseBudget.fixed
#print axioms TreeThree.PhaseBudget.fixed
#print axioms TreeThree.DoubleTax.capacity
#print axioms TreeThree.DoubleTax.before
#print axioms TreeThree.DoubleTax.constraint
#check TreeThree.DoubleTax.double
#print axioms TreeThree.DoubleTax.double
#check TreeThree.DoubleTax.repeated
#print axioms TreeThree.DoubleTax.repeated
#print axioms TreeThree.DoubleTax.exactGrid
#check TreeThree.DoubleTax.comparison
#print axioms TreeThree.DoubleTax.comparison
#check TreeThree.DoubleTax.arithmetic
#print axioms TreeThree.DoubleTax.arithmetic

-- Separating large arms, extending the lower construction and inverting a stronger charge
#print axioms TreeThree.TrioNext.Prunable.between
#print axioms TreeThree.TrioNext.count
#print axioms TreeThree.TrioNext.descending
#print axioms TreeThree.TrioNext.globalCap
#print axioms TreeThree.TrioNext.closed
#print axioms TreeThree.TrioNext.Closed.lists
#print axioms TreeThree.TrioNext.Lists.card
#print axioms TreeThree.TrioNext.Closed.replace
#print axioms TreeThree.TrioNext.rectangle
#print axioms TreeThree.TrioNext.rectangleBound
#print axioms TreeThree.TrioNext.wideCap
#print axioms TreeThree.TrioNext.paid
#print axioms TreeThree.TrioNext.third
#print axioms TreeThree.TrioNext.Paid.lists
#print axioms TreeThree.TrioNext.Paid.sort
#print axioms TreeThree.TrioNext.Paid.narrow
#print axioms TreeThree.TrioNext.Paid.reduction
#check TreeThree.TrioNext.paidIff
#print axioms TreeThree.TrioNext.paidIff
#check TreeThree.TrioNext.tagged
#print axioms TreeThree.TrioNext.tagged
#print axioms TreeThree.TrioNext.reduceAt
#print axioms TreeThree.TrioNext.countAt
#print axioms TreeThree.TrioNext.pairWindows
#print axioms TreeThree.TrioNext.tripleWindows
#check TreeThree.TrioNext.actual
#print axioms TreeThree.TrioNext.actual
#print axioms TreeThree.TrioNext.threshold
#check TreeThree.TrioNext.adaptive
#print axioms TreeThree.TrioNext.adaptive
#print axioms TreeThree.ExtraWidth.rows
#print axioms TreeThree.ExtraWidth.oldWidth
#print axioms TreeThree.ExtraWidth.reserve
#print axioms TreeThree.ExtraWidth.capacity
#print axioms TreeThree.ExtraWidth.longer
#print axioms TreeThree.ExtraWidth.localGain
#check TreeThree.ExtraWidth.comparison
#print axioms TreeThree.ExtraWidth.comparison
#print axioms TreeThree.ScoreRun.pure
#print axioms TreeThree.ScoreRun.nextScore
#check TreeThree.ScoreRun.rounded
#print axioms TreeThree.ScoreRun.rounded
#print axioms TreeThree.TaxNext.transfer
#print axioms TreeThree.TaxNext.stepBound
#print axioms TreeThree.TaxNext.depthRange
#check TreeThree.TaxNext.growth
#print axioms TreeThree.TaxNext.growth
#print axioms TreeThree.TaxNext.strength
#print axioms TreeThree.TaxNext.capacity
#print axioms TreeThree.TaxNext.constraint
#check TreeThree.TaxNext.comparison
#print axioms TreeThree.TaxNext.comparison
#print axioms TreeThree.TaxNext.exactGrid
#print axioms TreeThree.TaxNext.repeated
#check TreeThree.TaxNext.arithmetic
#print axioms TreeThree.TaxNext.arithmetic
#print axioms TreeThree.TaxNext.arithmeticRepeated

-- Path and star recognition, one-count endgames and forced order
#print axioms TreeThree.RayShape.split
#print axioms TreeThree.RayShape.atRoot
#print axioms TreeThree.RayShape.crop
#print axioms TreeThree.RayShape.branching
#print axioms TreeThree.RayShape.twoSizes
#print axioms TreeThree.RayShape.size
#print axioms TreeThree.RayShape.mono
#print axioms TreeThree.RayShape.below
#print axioms TreeThree.RayShape.kindEq
#print axioms TreeThree.RayShape.rigid
#check TreeThree.RayShape.criterion
#print axioms TreeThree.RayShape.criterion
#print axioms TreeThree.TagTail.Formula.unique
#print axioms TreeThree.TagTail.counted
#print axioms TreeThree.TagTail.layer
#print axioms TreeThree.TagTail.oneShape
#print axioms TreeThree.TagTail.Thin.narrow
#print axioms TreeThree.TagTail.classify
#print axioms TreeThree.TagTail.lock
#print axioms TreeThree.TagTail.localCount
#print axioms TreeThree.TagTail.byClock
#print axioms TreeThree.TagTail.oneThird
#print axioms TreeThree.TagTail.pairCount
#print axioms TreeThree.TagTail.tripleCount
#print axioms TreeThree.TagTail.actual
#print axioms TreeThree.TagTail.reverseMatch
#print axioms TreeThree.TagTail.segment
#print axioms TreeThree.TagTail.delayFirst
#print axioms TreeThree.TagTail.descending
#print axioms TreeThree.TagTail.forced
#print axioms TreeThree.TagExact.past
#print axioms TreeThree.TagExact.dimensions
#print axioms TreeThree.TagExact.shift
#print axioms TreeThree.TagExact.onto
#print axioms TreeThree.TagExact.straight
#print axioms TreeThree.TagExact.Line.cover
#print axioms TreeThree.TagExact.Cheap.unique
#print axioms TreeThree.TagExact.tally
#print axioms TreeThree.TagExact.arithmetic
#print axioms TreeThree.TagExact.empty
#print axioms TreeThree.TagExact.solve
#check TreeThree.TagExact.localTest
#print axioms TreeThree.TagExact.localTest
#print axioms TreeThree.TagExact.early
#print axioms TreeThree.TagExact.parity
#print axioms TreeThree.TagExact.pairSolved
#print axioms TreeThree.TagExact.tripleSolved
#check TreeThree.TagExact.actual
#print axioms TreeThree.TagExact.actual

-- Closure and first-move recovery in the two residual games
#print axioms TreeThree.Profile.Maxed.omittedNext
#print axioms TreeThree.Profile.Maxed.above
#print axioms TreeThree.RayShape.separate
#print axioms TreeThree.TagPeak.first
#print axioms TreeThree.TagPeak.atClosure
#print axioms TreeThree.TagPeak.shared
#print axioms TreeThree.TagPeak.witnesses
#print axioms TreeThree.TagPeak.grow
#print axioms TreeThree.TagPeak.compareTop
#print axioms TreeThree.TagPeak.full
#print axioms TreeThree.TagPeak.recover
#print axioms TreeThree.TagPeak.recovery
#check TreeThree.TagPeak.probes
#print axioms TreeThree.TagPeak.probes
#check TreeThree.TagPeak.iffNext
#print axioms TreeThree.TagPeak.iffNext
#print axioms TreeThree.TagPeak.onlyOne
#check TreeThree.TagPeak.actual
#print axioms TreeThree.TagPeak.actual

-- Guarded lower bounds and two variable-depth upper comparisons
#print axioms TreeThree.GuardPair.forkSize
#print axioms TreeThree.GuardPair.cancel
#print axioms TreeThree.GuardPair.dive
#print axioms TreeThree.GuardPair.reject
#print axioms TreeThree.GuardPair.reflect
#print axioms TreeThree.GuardPair.blocks
#check TreeThree.GuardPair.allRows
#print axioms TreeThree.GuardPair.allRows
#print axioms TreeThree.GuardPair.rowsFrom
#print axioms TreeThree.GuardPair.rows
#print axioms TreeThree.GuardTriple.price
#print axioms TreeThree.GuardTriple.reflect
#print axioms TreeThree.GuardTriple.play
#print axioms TreeThree.GuardTriple.funded
#print axioms TreeThree.GuardTriple.blocks
#check TreeThree.GuardTriple.allRows
#print axioms TreeThree.GuardTriple.allRows
#check TreeThree.GuardTriple.actual
#print axioms TreeThree.GuardTriple.actual
#print axioms TreeThree.GuardWidth.longer
#print axioms TreeThree.GuardWidth.previous
#print axioms TreeThree.GuardWidth.rich
#print axioms TreeThree.GuardWidth.middleFunds
#print axioms TreeThree.GuardWidth.firstStage
#print axioms TreeThree.GuardWidth.reserve
#check TreeThree.GuardWidth.advancement
#print axioms TreeThree.GuardWidth.advancement
#print axioms TreeThree.GuardWidth.capacity
#print axioms TreeThree.GuardWidth.longerClock
#print axioms TreeThree.TaxLeap.scale
#print axioms TreeThree.TaxLeap.supply
#print axioms TreeThree.TaxLeap.realize
#print axioms TreeThree.TaxLeap.global
#print axioms TreeThree.TaxLeap.moreBound
#print axioms TreeThree.TaxLeap.oneJump
#print axioms TreeThree.TaxLeap.twoJumps
#print axioms TreeThree.TaxLeap.growth
#print axioms TreeThree.TaxLeap.sufficient
#print axioms TreeThree.TaxLeap.headroom
#print axioms TreeThree.TaxLeap.reach
#print axioms TreeThree.TaxLeap.capacity
#print axioms TreeThree.TaxLeap.constraint
#print axioms TreeThree.TaxLeap.exactGrid
#print axioms TreeThree.TaxLeap.upper
#print axioms TreeThree.TaxLeap.strict
#check TreeThree.TaxLeap.repeated
#print axioms TreeThree.TaxLeap.repeated
#print axioms TreeThree.TaxLeap.arithmeticRepeated
#print axioms TreeThree.TaxLeap.arithmetic
#print axioms TreeThree.TaxLeap.paid
#print axioms TreeThree.TaxLeap.arithmeticPaid
#print axioms TreeThree.TaxLeap.Guard.guarded
#print axioms TreeThree.TaxLeap.Guard.outer
#print axioms TreeThree.TaxLeap.Guard.store
#print axioms TreeThree.TaxLeap.Guard.bareWrap
#print axioms TreeThree.TaxLeap.Guard.supply
#print axioms TreeThree.TaxLeap.Guard.global
#print axioms TreeThree.TaxLeap.Diagonal.replay
#print axioms TreeThree.TaxLeap.Diagonal.achieve
#print axioms TreeThree.TaxLeap.Diagonal.global
#print axioms TreeThree.TaxLeap.Diagonal.fits
#print axioms TreeThree.TaxLeap.Diagonal.headroom
#print axioms TreeThree.TaxLeap.Diagonal.mono
#print axioms TreeThree.TaxLeap.Diagonal.capacity
#print axioms TreeThree.TaxLeap.Diagonal.constraint
#print axioms TreeThree.TaxLeap.Diagonal.gapBound
#check TreeThree.TaxLeap.Diagonal.upper
#print axioms TreeThree.TaxLeap.Diagonal.upper
#print axioms TreeThree.TaxLeap.Diagonal.exactGrid
#check TreeThree.TaxLeap.Diagonal.full
#print axioms TreeThree.TaxLeap.Diagonal.full
#print axioms TreeThree.TaxLeap.Diagonal.arithmeticFull
#print axioms TreeThree.TaxLeap.Diagonal.repeated
#print axioms TreeThree.TaxLeap.Diagonal.arithmeticRepeated
#print axioms TreeThree.TaxLeap.Diagonal.strict
#check TreeThree.TaxLeap.Diagonal.arithmetic
#print axioms TreeThree.TaxLeap.Diagonal.arithmetic
#check TreeThree.TaxLeap.Diagonal.paid
#print axioms TreeThree.TaxLeap.Diagonal.paid
#print axioms TreeThree.TaxLeap.Diagonal.arithmeticPaid

-- Recovering the opening and counting exclusions in capped plays.
#print axioms TreeThree.OpeningSix.upper
#check TreeThree.OpeningSix.sharp
#print axioms TreeThree.OpeningSix.sharp
#print axioms TreeThree.OpeningSix.actual
#print axioms TreeThree.OpeningSix.count
#print axioms TreeThree.OpeningSix.ceilingMax
#check TreeThree.OpeningSix.ceilingActual
#print axioms TreeThree.OpeningSix.ceilingActual
#print axioms TreeThree.OpeningSix.oneSlot
#print axioms TreeThree.OpeningSix.lower
#print axioms TreeThree.OpeningSix.star
#print axioms TreeThree.OpeningSix.choices
#check TreeThree.Second.actual
#print axioms TreeThree.Second.actual
#print axioms TreeThree.Second.putCancel
#print axioms TreeThree.Second.slotSizes
#print axioms TreeThree.Second.obstruction
#print axioms TreeThree.Second.between
#print axioms TreeThree.Second.secondCost
#print axioms TreeThree.SecondCap.firstCatalog
#print axioms TreeThree.SecondCap.secondCatalog
#print axioms TreeThree.SecondCap.capCatalog
#print axioms TreeThree.SecondCap.fill
#print axioms TreeThree.SecondCap.fixed
#print axioms TreeThree.SecondCap.prefixUnder
#print axioms TreeThree.SecondCap.prefixOf
#print axioms TreeThree.SecondCap.exactLength
#print axioms TreeThree.SecondCap.minimizes
#check TreeThree.SecondCap.optimalPair
#print axioms TreeThree.SecondCap.optimalPair
#print axioms TreeThree.SecondCap.certificate
#check TreeThree.SecondCap.three
#print axioms TreeThree.SecondCap.three
#print axioms TreeThree.SecondProbe.twice
#print axioms TreeThree.SecondProbe.forced
#print axioms TreeThree.SecondProbe.twiceLift
#print axioms TreeThree.SecondLift.critical
#print axioms TreeThree.SecondLift.unequal
#print axioms TreeThree.SecondLift.two
#check TreeThree.SecondLift.above
#print axioms TreeThree.SecondLift.above
#print axioms TreeThree.SecondLift.tripleTwo
#print axioms TreeThree.SecondLift.pairTwo
#print axioms TreeThree.SecondLift.extraDegree
#print axioms TreeThree.SecondLift.shortGrowth
#print axioms TreeThree.SecondLift.shortDegree
#print axioms TreeThree.SecondLift.triple
#print axioms TreeThree.SecondLift.branchEscape
#print axioms TreeThree.SecondLift.unaryEscape
#print axioms TreeThree.SecondLift.escape
#print axioms TreeThree.SecondMenu.menu
#print axioms TreeThree.SecondMin.root
#print axioms TreeThree.SecondMin.suffixUnique
#check TreeThree.SecondMin.twoReady
#print axioms TreeThree.SecondMin.twoReady
#check TreeThree.SecondMin.opening
#print axioms TreeThree.SecondMin.opening
#print axioms TreeThree.SecondMin.distinctSlots
#print axioms TreeThree.SecondMin.eitherRich
#print axioms TreeThree.SecondMin.noSwap
#print axioms TreeThree.SecondProbe.mixedGood
#print axioms TreeThree.SecondProbe.mixedFree
#print axioms TreeThree.SecondRay.reciprocalUp
#print axioms TreeThree.SecondRay.removeLeaf
#print axioms TreeThree.SecondRay.reciprocalLeaf
#print axioms TreeThree.SecondRay.distinguish
#print axioms TreeThree.SecondRay.plain
#print axioms TreeThree.Second.uniqueFull
#print axioms TreeThree.Second.readyFull
#print axioms TreeThree.Second.suffixUnique
#print axioms TreeThree.Second.twoReady
#print axioms TreeThree.Second.Outside.ready
#print axioms TreeThree.Second.selected
#print axioms TreeThree.Second.shadow
#print axioms TreeThree.Second.root
#print axioms TreeThree.Second.opening
#print axioms TreeThree.Second.common
#print axioms TreeThree.Second.liveTop
#print axioms TreeThree.Second.aligned
#check TreeThree.Second.sameLive
#print axioms TreeThree.Second.sameLive
#print axioms TreeThree.SecondProbe.ten
#print axioms TreeThree.SecondProbe.three
#check TreeThree.SecondProbe.actual
#print axioms TreeThree.SecondProbe.actual
#print axioms TreeThree.Second.thirdCost
#check TreeThree.Second.selectedThird
#print axioms TreeThree.Second.selectedThird
#print axioms TreeThree.Second.thirdSwap
#check TreeThree.Second.threeCosts
#print axioms TreeThree.Second.threeCosts
#check TreeThree.Second.thirdActual
#print axioms TreeThree.Second.thirdActual
#print axioms TreeThree.GuardPrefix.extend
#print axioms TreeThree.GuardPrefix.weakStep
#print axioms TreeThree.GuardPrefix.price
#print axioms TreeThree.GuardPrefix.reflect
#print axioms TreeThree.GuardPrefix.separate
#print axioms TreeThree.GuardPrefix.pack
#check TreeThree.GuardPrefix.prepend
#print axioms TreeThree.GuardPrefix.prepend
#print axioms TreeThree.GuardPrefix.startCost
#print axioms TreeThree.GuardPrefix.seed
#print axioms TreeThree.GuardPrefix.bound
#check TreeThree.GuardPrefix.actual
#print axioms TreeThree.GuardPrefix.actual
#print axioms TreeThree.PrefixWidth.count
#print axioms TreeThree.PrefixWidth.mono
#print axioms TreeThree.PrefixWidth.grow
#print axioms TreeThree.PrefixWidth.more
#print axioms TreeThree.PrefixWidth.ahead
#print axioms TreeThree.PrefixWidth.pairSteps
#print axioms TreeThree.PrefixWidth.earlier
#print axioms TreeThree.PrefixWidth.steps
#print axioms TreeThree.PrefixWidth.larger
#print axioms TreeThree.PrefixWidth.budgetGain
#print axioms TreeThree.PrefixWidth.rich
#check TreeThree.PrefixWidth.surplus
#print axioms TreeThree.PrefixWidth.surplus
#print axioms TreeThree.PrefixWidth.firstStage
#print axioms TreeThree.PrefixWidth.reserve
#print axioms TreeThree.PrefixWidth.budget
#print axioms TreeThree.PrefixWidth.capacity
#print axioms TreeThree.PrefixWidth.localGap
#check TreeThree.PrefixWidth.scoreGap
#print axioms TreeThree.PrefixWidth.scoreGap
#print axioms TreeThree.GuardTriple.reflectBarrier
#print axioms TreeThree.GuardTriple.playBarrier
#print axioms TreeThree.GraftTag.size
#print axioms TreeThree.GraftTag.barrier
#print axioms TreeThree.GraftTag.order
#print axioms TreeThree.GraftTag.last
#print axioms TreeThree.GraftRows.reflects
#print axioms TreeThree.GraftRows.clear
#print axioms TreeThree.GraftRows.one
#print axioms TreeThree.GraftRows.countdown
#print axioms TreeThree.GraftRows.grows
#print axioms TreeThree.GraftRows.resets
#print axioms TreeThree.GraftRows.startLe
#check TreeThree.GraftRows.bound
#print axioms TreeThree.GraftRows.bound
#check TreeThree.GraftRows.actual
#print axioms TreeThree.GraftRows.actual
#print axioms TreeThree.GraftWidth.compare
#print axioms TreeThree.GraftWidth.jumpMono
#print axioms TreeThree.GraftWidth.old
#print axioms TreeThree.GraftWidth.earlier
#print axioms TreeThree.GraftWidth.firstJump
#print axioms TreeThree.GraftWidth.secondJump
#print axioms TreeThree.GraftWidth.ahead
#print axioms TreeThree.GraftWidth.floor
#print axioms TreeThree.GraftWidth.larger
#print axioms TreeThree.GraftWidth.large
#print axioms TreeThree.GraftWidth.firstBig
#print axioms TreeThree.GraftWidth.secondBig
#print axioms TreeThree.GraftWidth.budgetGain
#print axioms TreeThree.GraftWidth.rich
#check TreeThree.GraftWidth.surplus
#print axioms TreeThree.GraftWidth.surplus
#print axioms TreeThree.GraftWidth.firstStage
#check TreeThree.GraftWidth.reserve
#print axioms TreeThree.GraftWidth.reserve
#print axioms TreeThree.GraftWidth.budget
#check TreeThree.GraftWidth.capacity
#print axioms TreeThree.GraftWidth.capacity
#print axioms TreeThree.GraftWidth.previous
#print axioms TreeThree.GraftWidth.localGap
#print axioms TreeThree.ArmReplay.stemSize
#print axioms TreeThree.ArmReplay.stemIn
#print axioms TreeThree.ArmReplay.stemCancel
#print axioms TreeThree.ArmReplay.price
#print axioms TreeThree.ArmReplay.allow
#print axioms TreeThree.ArmReplay.reflect
#print axioms TreeThree.ArmReplay.length
#print axioms TreeThree.ArmReplay.member
#print axioms TreeThree.ArmReplay.play
#print axioms TreeThree.ArmReplay.encode
#check TreeThree.ArmReplay.replay
#print axioms TreeThree.ArmReplay.replay
#print axioms TreeThree.BinaryDelay.closed
#print axioms TreeThree.BinaryDelay.forkBinary
#print axioms TreeThree.BinaryDelay.patternSize
#print axioms TreeThree.BinaryDelay.sub
#print axioms TreeThree.BinaryDelay.missing
#print axioms TreeThree.BinaryDelay.code
#print axioms TreeThree.BinaryDelay.positive
#print axioms TreeThree.BinaryDelay.warm
#print axioms TreeThree.BinaryDelay.exactSupply
#print axioms TreeThree.BinaryDelay.raiseTower
#print axioms TreeThree.BinaryDelay.reach
#print axioms TreeThree.BinaryDelay.large
#print axioms TreeThree.BinaryDelay.pays
#print axioms TreeThree.BinaryDelay.space
#check TreeThree.BinaryDelay.delay
#print axioms TreeThree.BinaryDelay.delay
#print axioms TreeThree.BinaryDelay.length
#print axioms TreeThree.BinaryDelay.before
#check TreeThree.BinaryDelay.forced
#print axioms TreeThree.BinaryDelay.forced
#print axioms TreeThree.BinaryDelay.first
#check TreeThree.BinaryDelay.actual
#print axioms TreeThree.BinaryDelay.actual
#check TreeThree.BinaryDelay.nextThree
#print axioms TreeThree.BinaryDelay.nextThree
#print axioms TreeThree.BinaryDelay.explicit
#check TreeThree.BinaryDelay.atStart
#print axioms TreeThree.BinaryDelay.atStart
#print axioms TreeThree.FourthFan.Overlap.symm
#check TreeThree.FourthFan.fan
#print axioms TreeThree.FourthFan.fan
#print axioms TreeThree.FourthFan.Fan.atMostOne
#print axioms TreeThree.FourthFan.Fan.distinct
#print axioms TreeThree.FourthFan.Fan.exception
#print axioms TreeThree.FourthFan.Fan.avoidOne
#check TreeThree.FourthFan.Fan.avoidTwo
#print axioms TreeThree.FourthFan.Fan.avoidTwo
#print axioms TreeThree.VectorTag.mass_append
#print axioms TreeThree.VectorTag.hits_append
#print axioms TreeThree.VectorTag.mass_replicate
#print axioms TreeThree.VectorTag.hits_self
#print axioms TreeThree.VectorTag.hits_zero
#print axioms TreeThree.VectorTag.size
#print axioms TreeThree.VectorTag.barrier
#print axioms TreeThree.VectorTag.counts
#print axioms TreeThree.VectorTag.last
#print axioms TreeThree.VectorGrowth.advance
#print axioms TreeThree.VectorGrowth.grow
#print axioms TreeThree.VectorGrowth.diagGrow
#print axioms TreeThree.VectorGrowth.mono
#print axioms TreeThree.VectorGrowth.depth
#print axioms TreeThree.VectorGrowth.diagMono
#print axioms TreeThree.VectorGrowth.seedTags
#print axioms TreeThree.VectorGrowth.seedLarge
#print axioms TreeThree.VectorRun.Run.imp
#print axioms TreeThree.VectorRun.funded
#print axioms TreeThree.VectorRun.row
#print axioms TreeThree.VectorRun.Run.follow
#print axioms TreeThree.VectorRun.countdown
#print axioms TreeThree.VectorRun.cubic
#check TreeThree.VectorRun.vector
#print axioms TreeThree.VectorRun.vector
#print axioms TreeThree.VectorPlay.marker
#print axioms TreeThree.VectorPlay.phase
#print axioms TreeThree.VectorPlay.launch
#print axioms TreeThree.VectorPlay.insert
#check TreeThree.VectorPlay.bound
#print axioms TreeThree.VectorPlay.bound
#check TreeThree.VectorPlay.actual
#print axioms TreeThree.VectorPlay.actual
#print axioms TreeThree.VectorWidth.old
#print axioms TreeThree.VectorWidth.earlier
#print axioms TreeThree.VectorWidth.firstPhase
#print axioms TreeThree.VectorWidth.ahead
#print axioms TreeThree.VectorWidth.floor
#print axioms TreeThree.VectorWidth.larger
#print axioms TreeThree.VectorWidth.large
#print axioms TreeThree.VectorWidth.firstBig
#print axioms TreeThree.VectorWidth.secondBig
#print axioms TreeThree.VectorWidth.budgetGain
#print axioms TreeThree.VectorWidth.rich
#check TreeThree.VectorWidth.surplus
#print axioms TreeThree.VectorWidth.surplus
#print axioms TreeThree.VectorWidth.firstStage
#check TreeThree.VectorWidth.reserve
#print axioms TreeThree.VectorWidth.reserve
#print axioms TreeThree.VectorWidth.budget
#check TreeThree.VectorWidth.capacity
#print axioms TreeThree.VectorWidth.capacity
#print axioms TreeThree.VectorWidth.previous
#print axioms TreeThree.VectorWidth.localGap
#print axioms TreeThree.NestLetters.binaryAlphabet
#print axioms TreeThree.NestLetters.alphabetStrong
#check TreeThree.NestLetters.alphabet
#print axioms TreeThree.NestLetters.alphabet
#print axioms TreeThree.NestCost.openSpace
#print axioms TreeThree.NestCost.closeSpace
#print axioms TreeThree.NestCost.charge
#print axioms TreeThree.NestCost.update
#print axioms TreeThree.NestGrowth.vecGrow
#print axioms TreeThree.NestGrowth.grow
#print axioms TreeThree.NestGrowth.rise
#print axioms TreeThree.NestGrowth.vecMono
#print axioms TreeThree.NestGrowth.vecDepth
#print axioms TreeThree.NestGrowth.hMono
#print axioms TreeThree.NestGrowth.hDepth
#print axioms TreeThree.NestGrowth.mono
#print axioms TreeThree.NestGrowth.first
#check TreeThree.NestGrowth.covers
#print axioms TreeThree.NestGrowth.covers
#print axioms TreeThree.NestRun.Fill.restrict
#print axioms TreeThree.NestRun.Fill.absent
#print axioms TreeThree.NestRun.Fill.record
#print axioms TreeThree.NestRun.digits
#check TreeThree.NestRun.stages
#print axioms TreeThree.NestRun.stages
#print axioms TreeThree.NestRun.seedBig
#print axioms TreeThree.NestRun.phase
#check TreeThree.NestRun.launch
#print axioms TreeThree.NestRun.launch
#check TreeThree.NestRun.bound
#print axioms TreeThree.NestRun.bound
#check TreeThree.NestRun.actual
#print axioms TreeThree.NestRun.actual
#print axioms TreeThree.NestWidth.old
#print axioms TreeThree.NestWidth.earlier
#print axioms TreeThree.NestWidth.previousBank
#check TreeThree.NestWidth.firstPhase
#print axioms TreeThree.NestWidth.firstPhase
#print axioms TreeThree.NestWidth.ahead
#print axioms TreeThree.NestWidth.floor
#print axioms TreeThree.NestWidth.larger
#print axioms TreeThree.NestWidth.large
#print axioms TreeThree.NestWidth.firstBig
#print axioms TreeThree.NestWidth.secondBig
#print axioms TreeThree.NestWidth.budgetGain
#print axioms TreeThree.NestWidth.rich
#check TreeThree.NestWidth.surplus
#print axioms TreeThree.NestWidth.surplus
#print axioms TreeThree.NestWidth.firstStage
#check TreeThree.NestWidth.reserve
#print axioms TreeThree.NestWidth.reserve
#print axioms TreeThree.NestWidth.budget
#check TreeThree.NestWidth.capacity
#print axioms TreeThree.NestWidth.capacity
#print axioms TreeThree.NestWidth.previous
#print axioms TreeThree.NestWidth.localGap
#print axioms TreeThree.FullCode.fullSize
#print axioms TreeThree.FullCode.fullIn
#print axioms TreeThree.FullCode.fullStrict
#print axioms TreeThree.FullCode.fullDegree
#check TreeThree.FullCode.compileStrict
#print axioms TreeThree.FullCode.compileStrict
#print axioms TreeThree.FullCode.compile
#print axioms TreeThree.FullSize.fit
#print axioms TreeThree.MixPair.packSize
#print axioms TreeThree.MixPair.doubleSize
#print axioms TreeThree.MixPair.reflect
#print axioms TreeThree.MixPair.exclude
#print axioms TreeThree.MixReplay.reflect
#print axioms TreeThree.MixReplay.length
#print axioms TreeThree.MixReplay.member
#print axioms TreeThree.MixReplay.price
#print axioms TreeThree.MixReplay.play
#print axioms TreeThree.MixReplay.encode
#print axioms TreeThree.MixReplay.replay
#print axioms TreeThree.MixOrder.vec
#print axioms TreeThree.MixOrder.either
#print axioms TreeThree.MixOrder.both
#print axioms TreeThree.MixOrder.orient
#print axioms TreeThree.MixOrder.Both.price
#print axioms TreeThree.MixOrder.Both.wrap
#print axioms TreeThree.MixOrder.twoMissing
#print axioms TreeThree.MixCode.choose
#print axioms TreeThree.MixCode.reflect
#print axioms TreeThree.MixCode.price
#check TreeThree.MixCode.longer
#print axioms TreeThree.MixCode.longer
#print axioms TreeThree.OneArm.closed
#print axioms TreeThree.OneArm.kit
#print axioms TreeThree.OneArm.delay
#check TreeThree.OneArm.forced
#print axioms TreeThree.OneArm.forced
#print axioms TreeThree.OneArm.eligible
#print axioms TreeThree.OneArm.before
#print axioms TreeThree.OneArm.through
#print axioms TreeThree.OneArm.first
#check TreeThree.OneArm.actual
#print axioms TreeThree.OneArm.actual
#print axioms TreeThree.StarWarm.price
#print axioms TreeThree.StarWarm.reflect
#print axioms TreeThree.StarWarm.high
#print axioms TreeThree.StarWarm.more
#print axioms TreeThree.StarWarm.avoid
#print axioms TreeThree.StarWarm.noStem
#print axioms TreeThree.StarWarm.noLarger
#print axioms TreeThree.StarWarm.starInThree
#print axioms TreeThree.StarWarm.combLow
#print axioms TreeThree.StarWarm.mapped
#print axioms TreeThree.StarWarm.graftPlay
#print axioms TreeThree.StarWarm.smallNo
#print axioms TreeThree.StarWarm.noSmall
#print axioms TreeThree.StarWarm.tinyPlay
#print axioms TreeThree.StarWarm.shortPlay
#print axioms TreeThree.StarWarm.shortSize
#print axioms TreeThree.StarWarm.tinySize
#print axioms TreeThree.StarWarm.row5size
#print axioms TreeThree.StarWarm.row5low
#print axioms TreeThree.StarWarm.row5high
#print axioms TreeThree.StarWarm.row5Play
#print axioms TreeThree.StarWarm.combRow
#print axioms TreeThree.StarWarm.payload
#print axioms TreeThree.StarWarm.fitsA
#print axioms TreeThree.StarWarm.notXA
#print axioms TreeThree.StarWarm.notBX
#print axioms TreeThree.StarWarm.moveCost
#print axioms TreeThree.StarWarm.moveCancel
#print axioms TreeThree.StarWarm.rowPlay
#print axioms TreeThree.StarWarm.Good.three
#print axioms TreeThree.StarWarm.openingGood
#print axioms TreeThree.StarWarm.goodTail
#print axioms TreeThree.StarWarm.goodMove
#print axioms TreeThree.StarWarm.antiOpen
#print axioms TreeThree.StarWarm.antiSecond
#print axioms TreeThree.StarWarm.antiMove
#print axioms TreeThree.StarWarm.general
#check TreeThree.StarWarm.actual
#print axioms TreeThree.StarWarm.actual
#print axioms TreeThree.StarHigh.skipFull
#print axioms TreeThree.StarHigh.above
#print axioms TreeThree.StarHigh.fullBig
#print axioms TreeThree.StarHigh.make
#print axioms TreeThree.StarHigh.fullBound
#print axioms TreeThree.StarHigh.feeBound
#print axioms TreeThree.StarHigh.pay
#print axioms TreeThree.StarHigh.highAt
#check TreeThree.StarHigh.high
#print axioms TreeThree.StarHigh.high
#print axioms TreeThree.StarHigh.first
#print axioms TreeThree.StarHigh.before
#check TreeThree.StarHigh.forced
#print axioms TreeThree.StarHigh.forced
#print axioms TreeThree.StarSpare.packSize
#print axioms TreeThree.StarSpare.unpack
#print axioms TreeThree.StarSpare.send
#print axioms TreeThree.StarSpare.High.map
#print axioms TreeThree.StarSpare.Two.map
#print axioms TreeThree.StarSpare.choose
#print axioms TreeThree.StarSpare.Image.reflect
#print axioms TreeThree.StarSpare.Image.avoid
#print axioms TreeThree.StarSpare.Image.costBound
#print axioms TreeThree.StarSpare.Image.allowed
#print axioms TreeThree.StarSpare.replay
#print axioms TreeThree.StarSpare.exclude
#print axioms TreeThree.StarSpare.excludeFull
#check TreeThree.StarSpare.split
#print axioms TreeThree.StarSpare.split
#print axioms TreeThree.StarChoice.extension
#print axioms TreeThree.StarChoice.candidateCost
#check TreeThree.StarChoice.choose
#print axioms TreeThree.StarChoice.choose
#print axioms TreeThree.StarChoice.layer
#print axioms TreeThree.StarChoice.six
#print axioms TreeThree.StarTypes.One.map
#print axioms TreeThree.StarTypes.Two.map
#print axioms TreeThree.StarTypes.Two.one
#print axioms TreeThree.StarTypes.Large.map
#print axioms TreeThree.StarTypes.Warm.map
#print axioms TreeThree.StarTypes.price
#print axioms TreeThree.StarTypes.lowFacts
#print axioms TreeThree.StarTypes.plainFacts
#print axioms TreeThree.StarTypes.pairFacts
#print axioms TreeThree.StarTypes.lowCompare
#print axioms TreeThree.StarTypes.plainCompare
#print axioms TreeThree.StarTypes.kitExists
#print axioms TreeThree.StarTypes.packLarge
#print axioms TreeThree.StarTypes.pairCompare
#print axioms TreeThree.StarTypes.choose
#print axioms TreeThree.StarTypes.Recode.separate
#print axioms TreeThree.StarTypes.Recode.reflect
#print axioms TreeThree.StarTypes.Recode.eligible
#print axioms TreeThree.StarTypes.padThree
#print axioms TreeThree.StarTypes.Funded.pos
#print axioms TreeThree.StarTypes.Recode.bound
#print axioms TreeThree.StarTypes.length
#print axioms TreeThree.StarTypes.member
#print axioms TreeThree.StarTypes.play
#print axioms TreeThree.StarTypes.replay
#print axioms TreeThree.StarTypes.exclude
#print axioms TreeThree.StarTypes.actualFunds
#check TreeThree.StarTypes.actual
#print axioms TreeThree.StarTypes.actual
#print axioms TreeThree.StarTypes.actualFull
#check TreeThree.StarOpening.first
#print axioms TreeThree.StarOpening.first
#check TreeThree.StarOpening.next
#print axioms TreeThree.StarOpening.next
#check TreeThree.StarOpening.six
#print axioms TreeThree.StarOpening.six
#check TreeThree.StarOpening.actual
#print axioms TreeThree.StarOpening.actual
#print axioms TreeThree.StarBridge.imageSize
#print axioms TreeThree.StarBridge.imageOrder
#print axioms TreeThree.StarBridge.block
#check TreeThree.StarBridge.actual
#print axioms TreeThree.StarBridge.actual
#print axioms TreeThree.StarBridge.imageShape
#print axioms TreeThree.StarBridge.forced
#check TreeThree.StarOpening.uppercase
#print axioms TreeThree.StarOpening.uppercase
#print axioms TreeThree.StarSpare.Image.price
#print axioms TreeThree.StarSpare.replayWith
#print axioms TreeThree.StarTypes.excludeAt
#check TreeThree.StarDelay.target
#print axioms TreeThree.StarDelay.target
#print axioms TreeThree.StarDelay.exclude
#print axioms TreeThree.StarDelay.room
#check TreeThree.StarDelay.early
#print axioms TreeThree.StarDelay.early
#check TreeThree.StarDelay.forced
#print axioms TreeThree.StarDelay.forced
#print axioms TreeThree.StarDelay.onlyOne
#check TreeThree.StarDelay.two
#print axioms TreeThree.StarDelay.two
#print axioms TreeThree.StarDelay.second
#print axioms TreeThree.MiddleDelay.funds
#print axioms TreeThree.MiddleDelay.delay
#check TreeThree.MiddleDelay.early
#print axioms TreeThree.MiddleDelay.early
#check TreeThree.MiddleDelay.forced
#print axioms TreeThree.MiddleDelay.forced
#print axioms TreeThree.StarForms.elongatedSize
#print axioms TreeThree.StarForms.classify
#check TreeThree.StarSizes.second
#print axioms TreeThree.StarSizes.second
#print axioms TreeThree.StarList.armSize
#print axioms TreeThree.StarList.label
#check TreeThree.StarList.thirteen
#print axioms TreeThree.StarList.thirteen
#print axioms TreeThree.StarList.rowCost
#print axioms TreeThree.StarList.equalArms
#print axioms TreeThree.StarList.unequalArms
#check TreeThree.StarList.second
#print axioms TreeThree.StarList.second
#check TreeThree.StarList.uppercase
#print axioms TreeThree.StarList.uppercase
#print axioms TreeThree.MixedCases.fit
#print axioms TreeThree.MixedCases.choose
#print axioms TreeThree.MixedWarm.extend
#print axioms TreeThree.MixedWarm.kitX
#print axioms TreeThree.MixedWarm.kitY
#print axioms TreeThree.MixedWarm.general
#print axioms TreeThree.MixedWarm.actual
#print axioms TreeThree.MixedDelay.cap
#print axioms TreeThree.MixedDelay.make
#print axioms TreeThree.MixedDelay.largeD
#print axioms TreeThree.MixedDelay.fromD
#print axioms TreeThree.MixedDelay.guard
#print axioms TreeThree.MixedDelay.noUpper
#print axioms TreeThree.MixedDelay.fee
#print axioms TreeThree.MixedDelay.Mark.map
#print axioms TreeThree.MixedDelay.Want.map
#print axioms TreeThree.MixedDelay.mixedCompare
#print axioms TreeThree.MixedDelay.smallA
#print axioms TreeThree.MixedDelay.atLast
#print axioms TreeThree.MixedDelay.hasUpper
#print axioms TreeThree.MixedDelay.onlyUpper
#print axioms TreeThree.MixedDelay.upperHigh
#print axioms TreeThree.MixedDelay.markFixed
#print axioms TreeThree.MixedDelay.notMarked
#print axioms TreeThree.MixedDelay.wide
#print axioms TreeThree.MixedDelay.tight
#print axioms TreeThree.MixedDelay.upperCompare
#print axioms TreeThree.MixedDelay.fixedCompare
#print axioms TreeThree.MixedDelay.freeCompare
#print axioms TreeThree.MixedDelay.choose
#print axioms TreeThree.MixedDelay.Image.avoid
#print axioms TreeThree.MixedDelay.Image.reflect
#print axioms TreeThree.MixedDelay.positive
#print axioms TreeThree.MixedDelay.Image.eligible
#print axioms TreeThree.MixedDelay.Image.bound
#print axioms TreeThree.MixedDelay.replay
#print axioms TreeThree.MixedDelay.room
#check TreeThree.MixedDelay.early
#print axioms TreeThree.MixedDelay.early
#check TreeThree.MixedDelay.forced
#print axioms TreeThree.MixedDelay.forced
#check TreeThree.MixedList.eleven
#print axioms TreeThree.MixedList.eleven
#print axioms TreeThree.MixedList.rowCost
#check TreeThree.MixedList.second
#print axioms TreeThree.MixedList.second
#check TreeThree.MixedList.uppercase
#print axioms TreeThree.MixedList.uppercase
#print axioms TreeThree.FullCode.spineSize
#print axioms TreeThree.FullCode.spineIn
#print axioms TreeThree.FullCode.spineOrder
#print axioms TreeThree.MixedDelay.delayed
#print axioms TreeThree.PrefixReplay.replay
#check TreeThree.PrefixReplay.Code.early
#print axioms TreeThree.PrefixReplay.Code.early
#check TreeThree.PrefixReplay.Delayed.forced
#print axioms TreeThree.PrefixReplay.Delayed.forced
#print axioms TreeThree.PrefixReplay.Delayed.second
#print axioms TreeThree.SevenPath.pairSize
#print axioms TreeThree.SevenPath.splitSize
#print axioms TreeThree.SevenPath.pairHigh
#print axioms TreeThree.SevenPath.splitHigh
#print axioms TreeThree.SevenPath.noPair
#print axioms TreeThree.SevenPath.noSplit
#print axioms TreeThree.SevenPath.noPairSplit
#print axioms TreeThree.SevenPath.compile
#print axioms TreeThree.SevenSpine.markContains
#print axioms TreeThree.SevenSpine.markInto
#print axioms TreeThree.SevenSpine.markSize
#print axioms TreeThree.SevenSpine.markCancel
#print axioms TreeThree.SevenSpine.markAvoid
#print axioms TreeThree.SevenSpine.compile
#check TreeThree.SevenKit.path
#print axioms TreeThree.SevenKit.path
#check TreeThree.SevenKit.spine
#print axioms TreeThree.SevenKit.spine
#print axioms TreeThree.SevenKit.Kit.backPad
#print axioms TreeThree.SevenKit.Kit.middle
#print axioms TreeThree.SevenKit.Kit.omit
#print axioms TreeThree.SevenKit.Kit.large
#print axioms TreeThree.SevenKit.atIndex
#check TreeThree.SevenKit.Kit.compare
#print axioms TreeThree.SevenKit.Kit.compare
#print axioms TreeThree.StarObstruction.returns
#print axioms TreeThree.StarObstruction.seed
#check TreeThree.StarObstruction.obstruction
#print axioms TreeThree.StarObstruction.obstruction
#print axioms TreeThree.SevenTarget.separation
#print axioms TreeThree.SevenTarget.patch
#print axioms TreeThree.SevenTarget.ending
#print axioms TreeThree.SevenTarget.safe
#print axioms TreeThree.SevenTarget.choose
#print axioms TreeThree.SevenTarget.avoid
#print axioms TreeThree.SevenTarget.Image.separate
#print axioms TreeThree.SevenTarget.Image.reflect
#print axioms TreeThree.SevenTarget.rowBound
#print axioms TreeThree.SevenTarget.fee
#print axioms TreeThree.SevenTarget.Image.bound
#print axioms TreeThree.SevenTarget.Image.legal
#check TreeThree.SevenTarget.code
#print axioms TreeThree.SevenTarget.code
#print axioms TreeThree.SevenWarm.Tagged.first
#print axioms TreeThree.SevenWarm.Tagged.separate
#print axioms TreeThree.SevenWarm.tagged
#print axioms TreeThree.SevenWarm.smaller
#print axioms TreeThree.SevenWarm.rows
#print axioms TreeThree.SevenWarm.simple
#print axioms TreeThree.SevenWarm.extra
#check TreeThree.SevenWarm.spine
#print axioms TreeThree.SevenWarm.spine
#check TreeThree.SevenWarm.path
#print axioms TreeThree.SevenWarm.path
#print axioms TreeThree.SevenList.both
#check TreeThree.SevenList.delay
#print axioms TreeThree.SevenList.delay
#check TreeThree.SevenList.forced
#print axioms TreeThree.SevenList.forced
#check TreeThree.SevenList.seven
#print axioms TreeThree.SevenList.seven
#print axioms TreeThree.SevenList.rowCost
#check TreeThree.SevenList.second
#print axioms TreeThree.SevenList.second
#print axioms TreeThree.SevenList.transferList
#check TreeThree.SevenList.uppercase
#print axioms TreeThree.SevenList.uppercase
#print axioms TreeThree.UnaryCube.encode
#print axioms TreeThree.UnaryCube.Spine.reflect
#print axioms TreeThree.UnaryCube.Spine.large
#print axioms TreeThree.UnaryCube.highY
#print axioms TreeThree.UnaryCube.Spine.miss
#print axioms TreeThree.UnaryCube.Spine.size
#print axioms TreeThree.UnaryCube.choose
#print axioms TreeThree.UnaryCube.codedHigh
#print axioms TreeThree.UnaryCube.codedFew
#print axioms TreeThree.UnaryCube.Image.separate
#print axioms TreeThree.UnaryCube.Image.reflect
#print axioms TreeThree.UnaryCube.Image.bound
#print axioms TreeThree.UnaryCube.Image.legal
#check TreeThree.UnaryCube.code
#print axioms TreeThree.UnaryCube.code
#print axioms TreeThree.UnaryWarm.aSize
#print axioms TreeThree.UnaryWarm.bSize
#print axioms TreeThree.UnaryWarm.jSize
#print axioms TreeThree.UnaryWarm.dSize
#print axioms TreeThree.UnaryWarm.rSize
#print axioms TreeThree.UnaryWarm.pSize
#print axioms TreeThree.UnaryWarm.qSize
#print axioms TreeThree.UnaryWarm.zSize
#print axioms TreeThree.UnaryWarm.intoGraft
#print axioms TreeThree.UnaryWarm.ad
#print axioms TreeThree.UnaryWarm.dr
#print axioms TreeThree.UnaryWarm.dp
#print axioms TreeThree.UnaryWarm.dq
#print axioms TreeThree.UnaryWarm.dz
#print axioms TreeThree.UnaryWarm.rp
#print axioms TreeThree.UnaryWarm.rq
#print axioms TreeThree.UnaryWarm.pq
#print axioms TreeThree.UnaryWarm.rz
#print axioms TreeThree.UnaryWarm.pz
#print axioms TreeThree.UnaryWarm.qz
#print axioms TreeThree.UnaryWarm.lastCancel
#print axioms TreeThree.UnaryWarm.zCancel
#print axioms TreeThree.UnaryWarm.Quiet.low
#print axioms TreeThree.UnaryWarm.quietA
#print axioms TreeThree.UnaryWarm.quietNode
#print axioms TreeThree.UnaryWarm.Quiet.graft
#print axioms TreeThree.UnaryWarm.Quiet.up
#print axioms TreeThree.UnaryWarm.quietZ
#print axioms TreeThree.UnaryWarm.markB
#print axioms TreeThree.UnaryWarm.markJ
#print axioms TreeThree.UnaryWarm.markD
#print axioms TreeThree.UnaryWarm.markR
#print axioms TreeThree.UnaryWarm.markP
#print axioms TreeThree.UnaryWarm.markQ
#print axioms TreeThree.UnaryWarm.markZ
#print axioms TreeThree.UnaryWarm.Mark.same
#print axioms TreeThree.UnaryWarm.Mark.high
#print axioms TreeThree.UnaryWarm.Mark.hit
#print axioms TreeThree.UnaryWarm.tally
#print axioms TreeThree.UnaryWarm.Tally.good
#print axioms TreeThree.UnaryWarm.Tally.same
#print axioms TreeThree.UnaryWarm.Tally.start
#print axioms TreeThree.UnaryWarm.Run.fresh
#print axioms TreeThree.UnaryWarm.Run.add
#print axioms TreeThree.UnaryWarm.cost3
#print axioms TreeThree.UnaryWarm.start
#print axioms TreeThree.UnaryWarm.rows
#print axioms TreeThree.UnaryWarm.initial
#print axioms TreeThree.UnaryWarm.warm
#check TreeThree.UnaryWarm.actual
#print axioms TreeThree.UnaryWarm.actual
#check TreeThree.SixList.delayed
#print axioms TreeThree.SixList.delayed
#check TreeThree.SixList.forced
#print axioms TreeThree.SixList.forced
#check TreeThree.SixList.six
#print axioms TreeThree.SixList.six
#print axioms TreeThree.SixList.rowCost
#check TreeThree.SixList.second
#print axioms TreeThree.SixList.second
#check TreeThree.SixList.uppercase
#print axioms TreeThree.SixList.uppercase
#print axioms TreeThree.WordObstruction.endIn
#print axioms TreeThree.WordObstruction.back
#print axioms TreeThree.WordObstruction.starMiss
#print axioms TreeThree.WordObstruction.closed
#print axioms TreeThree.WordObstruction.bounded
#check TreeThree.WordObstruction.obstruction
#print axioms TreeThree.WordObstruction.obstruction
#check TreeThree.WordObstruction.escape
#print axioms TreeThree.WordObstruction.escape
#check TreeThree.SixTests.compare
#print axioms TreeThree.SixTests.compare
#print axioms TreeThree.SixTests.link
#check TreeThree.SixTests.lookup
#print axioms TreeThree.SixTests.lookup
#print axioms TreeThree.SixTests.outside
#print axioms TreeThree.SixTests.distinct
#check TreeThree.SixTests.ready
#print axioms TreeThree.SixTests.ready
#print axioms TreeThree.SixTests.rowEq
#print axioms TreeThree.SixTests.free
#check TreeThree.SixTests.response
#print axioms TreeThree.SixTests.response
#check TreeThree.SixTests.determine
#print axioms TreeThree.SixTests.determine
#check TreeThree.SixTests.recover
#print axioms TreeThree.SixTests.recover
#check TreeThree.SixTests.same
#print axioms TreeThree.SixTests.same
#print axioms TreeThree.Slot.choose
#print axioms TreeThree.Slot.noLarge
#print axioms TreeThree.Slot.gap
#print axioms TreeThree.Slot.larger
#print axioms TreeThree.Slot.wholeOne
#print axioms TreeThree.Slot.pairOne
#print axioms TreeThree.Slot.HighOne.fixed
#print axioms TreeThree.Slot.HighOne.few
#print axioms TreeThree.Slot.HighOne.project
#print axioms TreeThree.Slot.Image.reflect
#print axioms TreeThree.Slot.Image.separate
#print axioms TreeThree.Slot.Image.legal
#print axioms TreeThree.Slot.Image.price
#print axioms TreeThree.Slot.replay
#check TreeThree.Slot.exchange
#print axioms TreeThree.Slot.exchange
#check TreeThree.Slot.delayed
#print axioms TreeThree.Slot.delayed
#check TreeThree.Slot.forced
#print axioms TreeThree.Slot.forced
#check TreeThree.Slot.both
#print axioms TreeThree.Slot.both
#check TreeThree.Slot.minimum
#print axioms TreeThree.Slot.minimum
#check TreeThree.Slot.minimumForced
#print axioms TreeThree.Slot.minimumForced
#check TreeThree.Slot.noMinimum
#print axioms TreeThree.Slot.noMinimum
#print axioms TreeThree.ExtraWarm.warm
#check TreeThree.ExtraWarm.actual
#print axioms TreeThree.ExtraWarm.actual
#print axioms TreeThree.Extra.first
#print axioms TreeThree.Extra.splitIn
#check TreeThree.Extra.splitMiss
#print axioms TreeThree.Extra.splitMiss
#print axioms TreeThree.Extra.splitQuiet
#print axioms TreeThree.Extra.upperMiss
#print axioms TreeThree.Extra.noFork
#print axioms TreeThree.Extra.Pair.first
#print axioms TreeThree.Extra.Pair.second
#print axioms TreeThree.Extra.Pair.ban
#check TreeThree.Extra.Pair.back
#print axioms TreeThree.Extra.Pair.back
#print axioms TreeThree.Extra.choose
#print axioms TreeThree.Extra.middle
#print axioms TreeThree.Extra.Pair.one
#print axioms TreeThree.Extra.Image.separate
#print axioms TreeThree.Extra.rankMiss
#check TreeThree.Extra.Image.reflect
#print axioms TreeThree.Extra.Image.reflect
#print axioms TreeThree.Extra.Image.legal
#check TreeThree.Extra.Image.price
#print axioms TreeThree.Extra.Image.price
#check TreeThree.Extra.code
#print axioms TreeThree.Extra.code
#check TreeThree.Extra.delayed
#print axioms TreeThree.Extra.delayed
#print axioms TreeThree.Extra.affordable
#check TreeThree.Extra.forced
#print axioms TreeThree.Extra.forced
#print axioms TreeThree.Extra.taller
#check TreeThree.Extra.question
#print axioms TreeThree.Extra.question
#check TreeThree.Extra.two
#print axioms TreeThree.Extra.two
#check TreeThree.TwoRows.arms
#print axioms TreeThree.TwoRows.arms
#print axioms TreeThree.TwoRows.rowCost
#check TreeThree.TwoRows.larger
#print axioms TreeThree.TwoRows.larger
#check TreeThree.TwoRows.second
#print axioms TreeThree.TwoRows.second
#check TreeThree.TwoRows.answers
#print axioms TreeThree.TwoRows.answers
#check TreeThree.TwoRows.uppercase
#print axioms TreeThree.TwoRows.uppercase
#print axioms TreeThree.JointWarm.mid
#print axioms TreeThree.JointWarm.Middle.raise
#print axioms TreeThree.JointWarm.Upper.raise
#print axioms TreeThree.JointWarm.above
#print axioms TreeThree.JointWarm.fresh
#print axioms TreeThree.JointWarm.extra
#print axioms TreeThree.JointWarm.one
#print axioms TreeThree.JointWarm.good
#print axioms TreeThree.JointWarm.back
#print axioms TreeThree.JointWarm.Run.add
#print axioms TreeThree.JointWarm.cancel
#print axioms TreeThree.JointWarm.start
#print axioms TreeThree.JointWarm.different
#print axioms TreeThree.JointWarm.rows
#print axioms TreeThree.JointWarm.allJ
#print axioms TreeThree.JointWarm.second
#print axioms TreeThree.JointWarm.warm
#check TreeThree.JointWarm.actual
#print axioms TreeThree.JointWarm.actual
#print axioms TreeThree.JointQuiet.contains
#check TreeThree.JointQuiet.choose
#print axioms TreeThree.JointQuiet.choose
#print axioms TreeThree.JointQuiet.Params.midG
#print axioms TreeThree.JointQuiet.wholeOne
#print axioms TreeThree.JointQuiet.rawOne
#print axioms TreeThree.JointQuiet.pairOne
#print axioms TreeThree.JointQuiet.lowFacts
#print axioms TreeThree.JointQuiet.Image.separate
#print axioms TreeThree.JointQuiet.Image.legal
#check TreeThree.JointQuiet.Image.reflect
#print axioms TreeThree.JointQuiet.Image.reflect
#print axioms TreeThree.JointQuiet.Image.price
#check TreeThree.JointQuiet.code
#print axioms TreeThree.JointQuiet.code
#print axioms TreeThree.JointPack.Marked.map
#print axioms TreeThree.JointPack.Box.one
#print axioms TreeThree.JointPack.Box.mark
#print axioms TreeThree.JointPack.Box.sep
#print axioms TreeThree.JointPack.Box.compare
#print axioms TreeThree.JointPack.raw
#print axioms TreeThree.JointPack.Raw.noBox
#check TreeThree.UpperPack.make
#print axioms TreeThree.UpperPack.make
#print axioms TreeThree.JointPack.Kit.chooseImage
#print axioms TreeThree.JointPack.avoidStem
#print axioms TreeThree.JointPack.Box.extend
#print axioms TreeThree.JointPack.turn
#print axioms TreeThree.JointPack.padded
#check TreeThree.JointPack.Kit.reflect
#print axioms TreeThree.JointPack.Kit.reflect
#check TreeThree.JointPack.Kit.separate
#print axioms TreeThree.JointPack.Kit.separate
#print axioms TreeThree.JointPack.Kit.legal
#print axioms TreeThree.JointPack.Kit.bound
#print axioms TreeThree.JointPack.only
#print axioms TreeThree.JointPack.pure
#check TreeThree.JointPack.plain
#print axioms TreeThree.JointPack.plain
#check TreeThree.JointPack.upper
#print axioms TreeThree.JointPack.upper
#check TreeThree.JointForce.exchange
#print axioms TreeThree.JointForce.exchange
#check TreeThree.JointForce.add
#print axioms TreeThree.JointForce.add
#check TreeThree.JointForce.repeatCode
#print axioms TreeThree.JointForce.repeatCode
#print axioms TreeThree.JointForce.first
#print axioms TreeThree.JointForce.room
#print axioms TreeThree.JointForce.data
#print axioms TreeThree.JointForce.markedOf
#check TreeThree.JointForce.marked
#print axioms TreeThree.JointForce.marked
#print axioms TreeThree.JointForce.pair
#check TreeThree.JointForce.out
#print axioms TreeThree.JointForce.out
#check TreeThree.JointForce.second
#print axioms TreeThree.JointForce.second
#check TreeThree.JointForce.answers
#print axioms TreeThree.JointForce.answers
#print axioms TreeThree.ThirdShape.longer
#check TreeThree.ThirdShape.pick
#print axioms TreeThree.ThirdShape.pick
#print axioms TreeThree.JointForce.monoRow
#check TreeThree.JointForce.delay
#print axioms TreeThree.JointForce.delay
#check TreeThree.JointForce.forced
#print axioms TreeThree.JointForce.forced
#check TreeThree.JointForce.thirdCost
#print axioms TreeThree.JointForce.thirdCost
#check TreeThree.JointForce.third
#print axioms TreeThree.JointForce.third
#check TreeThree.JointForce.uppercase
#print axioms TreeThree.JointForce.uppercase
#print axioms TreeThree.FiveRows.sideSize
#check TreeThree.FiveRows.play
#print axioms TreeThree.FiveRows.play
#print axioms TreeThree.FiveRows.legal
#print axioms TreeThree.ChoiceArm.price
#check TreeThree.ChoiceArm.reflect
#print axioms TreeThree.ChoiceArm.reflect
#check TreeThree.ChoiceArm.separate
#print axioms TreeThree.ChoiceArm.separate
#print axioms TreeThree.ChoiceArm.fits
#print axioms TreeThree.ChoiceArm.noBig
#print axioms TreeThree.ChoiceArm.noTriple
#print axioms TreeThree.ChoiceArm.noJ
#print axioms TreeThree.ChoiceArm.noUpA
#print axioms TreeThree.ChoiceArm.noUpB
#check TreeThree.UpperStar.star
#print axioms TreeThree.UpperStar.star
#check TreeThree.DoubleStar.twice
#print axioms TreeThree.DoubleStar.twice
#print axioms TreeThree.DoubleStar.Star.mark
#print axioms TreeThree.DoubleStar.allHigh
#print axioms TreeThree.DoubleStar.Star.only
#print axioms TreeThree.DoubleStar.Star.few
#print axioms TreeThree.DoubleStar.liftJ
#print axioms TreeThree.DoubleStar.rawFacts
#print axioms TreeThree.DoubleStar.fixed
#print axioms TreeThree.DoubleStar.Star.project
#check TreeThree.DoubleStar.Star.double
#print axioms TreeThree.DoubleStar.Star.double
#print axioms TreeThree.DoubleStar.Star.small
#print axioms TreeThree.DoubleStar.rawBack
#print axioms TreeThree.DoubleStar.rawStar
#check TreeThree.DoubleStar.Image.reflect
#print axioms TreeThree.DoubleStar.Image.reflect
#check TreeThree.DoubleStar.Image.price
#print axioms TreeThree.DoubleStar.Image.price
#print axioms TreeThree.DoubleStar.forms
#print axioms TreeThree.DoubleStar.two
#print axioms TreeThree.DoubleStar.introRows
#print axioms TreeThree.DoubleStar.Star.safe
#check TreeThree.DoubleStar.Image.safe
#print axioms TreeThree.DoubleStar.Image.safe
#print axioms TreeThree.DoubleStar.Image.legal
#check TreeThree.DoubleStar.chooseStar
#print axioms TreeThree.DoubleStar.chooseStar
#print axioms TreeThree.DoubleStar.chooseTwo
#print axioms TreeThree.DoubleStar.chooseOne
#check TreeThree.DoubleStar.replace
#print axioms TreeThree.DoubleStar.replace
#print axioms TreeThree.DoubleStar.early
#check TreeThree.DoubleStar.out
#print axioms TreeThree.DoubleStar.out
#check TreeThree.DoubleStar.third
#print axioms TreeThree.DoubleStar.third
#check TreeThree.DoubleStar.layerTwo
#print axioms TreeThree.DoubleStar.layerTwo
#check TreeThree.DoubleStar.layerThree
#print axioms TreeThree.DoubleStar.layerThree
#check TreeThree.DoubleStar.uppercase
#print axioms TreeThree.DoubleStar.uppercase
#check TreeThree.TrioCutOpt.cut
#print axioms TreeThree.TrioCutOpt.cut
#print axioms TreeThree.MarkedPay.pay
#check TreeThree.MarkedPay.big
#print axioms TreeThree.MarkedPay.big
#check TreeThree.MarkedTrim.chain
#print axioms TreeThree.MarkedTrim.chain
#check TreeThree.MarkedTrim.reserve
#print axioms TreeThree.MarkedTrim.reserve
#print axioms TreeThree.MarkedCut.allowed
#check TreeThree.MarkedCut.expand
#print axioms TreeThree.MarkedCut.expand
#print axioms TreeThree.MarkedCut.above
#print axioms TreeThree.MarkedCut.fillBack
#check TreeThree.MarkedCut.filler
#print axioms TreeThree.MarkedCut.filler
#check TreeThree.MarkedCut.low
#print axioms TreeThree.MarkedCut.low
#check TreeThree.MarkedCut.price
#print axioms TreeThree.MarkedCut.price
#print axioms TreeThree.MarkedCut.imageLate
#check TreeThree.MarkedCut.avoid
#print axioms TreeThree.MarkedCut.avoid
#print axioms TreeThree.MarkedCut.orient
#check TreeThree.MarkedCut.replay
#print axioms TreeThree.MarkedCut.replay
#check TreeThree.MarkedCut.affordable
#print axioms TreeThree.MarkedCut.affordable
#print axioms TreeThree.MarkedCut.suffix
#check TreeThree.MarkedCut.atCut
#print axioms TreeThree.MarkedCut.atCut
#check TreeThree.MarkedCut.split
#print axioms TreeThree.MarkedCut.split
#check TreeThree.MarkedCut.Product.least
#print axioms TreeThree.MarkedCut.Product.least
#print axioms TreeThree.MarkedCut.finishOK
#print axioms TreeThree.MarkedCut.Product.marked
#check TreeThree.MarkedCut.product
#print axioms TreeThree.MarkedCut.product
#check TreeThree.MarkedCut.order
#print axioms TreeThree.MarkedCut.order
#print axioms TreeThree.MarkedCut.finishCost
#check TreeThree.MarkedCut.last
#print axioms TreeThree.MarkedCut.last
#check TreeThree.MarkedCut.stages
#print axioms TreeThree.MarkedCut.stages
#check TreeThree.MarkedCut.length
#print axioms TreeThree.MarkedCut.length
#print axioms TreeThree.MiddleCut.Raised.map
#print axioms TreeThree.MiddleCut.raised
#print axioms TreeThree.MiddleCut.bTop
#print axioms TreeThree.MiddleCut.literal
#print axioms TreeThree.MiddleCut.Pairs.orient
#check TreeThree.MiddleCut.expand
#print axioms TreeThree.MiddleCut.expand
#print axioms TreeThree.MiddleCut.productThree
#print axioms TreeThree.MiddleCut.between
#print axioms TreeThree.MiddleCut.shrink
#check TreeThree.MiddleCut.reserve
#print axioms TreeThree.MiddleCut.reserve
#check TreeThree.MiddleCut.warm
#print axioms TreeThree.MiddleCut.warm
#print axioms TreeThree.MiddlePacket.codePrice
#print axioms TreeThree.MiddlePacket.codeB
#print axioms TreeThree.MiddlePacket.codeG
#print axioms TreeThree.MiddlePacket.codeBack
#print axioms TreeThree.MiddlePacket.Gsize
#print axioms TreeThree.MiddlePacket.Rsize
#print axioms TreeThree.MiddlePacket.Btop
#print axioms TreeThree.MiddlePacket.Gmid
#print axioms TreeThree.MiddlePacket.stemMid
#print axioms TreeThree.MiddlePacket.Rmid
#print axioms TreeThree.MiddlePacket.forkMid
#print axioms TreeThree.MiddlePacket.packMid
#print axioms TreeThree.MiddlePacket.Hmid
#print axioms TreeThree.MiddlePacket.Kmid
#print axioms TreeThree.MiddlePacket.slotMid
#print axioms TreeThree.MiddlePacket.Hbig
#print axioms TreeThree.MiddlePacket.slotBig
#print axioms TreeThree.MiddlePacket.inSlot
#print axioms TreeThree.MiddlePacket.Hmiss
#check TreeThree.MiddlePacket.Hback
#print axioms TreeThree.MiddlePacket.Hback
#check TreeThree.MiddlePacket.Kback
#print axioms TreeThree.MiddlePacket.Kback
#print axioms TreeThree.MiddlePacket.raw
#check TreeThree.MiddlePacket.Image.make
#print axioms TreeThree.MiddlePacket.Image.make
#print axioms TreeThree.MiddlePacket.Image.choose
#print axioms TreeThree.MiddlePacket.Image.step
#print axioms TreeThree.MiddlePacket.Raw.arms
#print axioms TreeThree.MiddlePacket.Image.literal
#print axioms TreeThree.MiddlePacket.Image.product
#print axioms TreeThree.MiddlePacket.Raw.price
#check TreeThree.MiddlePacket.Image.price
#print axioms TreeThree.MiddlePacket.Image.price
#print axioms TreeThree.MiddlePacket.Raw.separate
#check TreeThree.MiddlePacket.Image.separate
#print axioms TreeThree.MiddlePacket.Image.separate
#print axioms TreeThree.MiddlePacket.Raw.reflect
#print axioms TreeThree.MiddlePacket.reflect
#check TreeThree.MiddlePacket.Image.reflect
#print axioms TreeThree.MiddlePacket.Image.reflect
#print axioms TreeThree.MiddleCut.pairsOfLiteral
#check TreeThree.MiddleCut.replay
#print axioms TreeThree.MiddleCut.replay
#print axioms TreeThree.MiddleCut.fillerPairs
#print axioms TreeThree.MiddleCut.fillerPrice
#check TreeThree.MiddleCut.fillerOrder
#print axioms TreeThree.MiddleCut.fillerOrder
#print axioms TreeThree.MiddleCut.fillerPlay
#print axioms TreeThree.MiddleCut.fee
#print axioms TreeThree.MiddleCut.early
#check TreeThree.MiddleCut.payRows
#print axioms TreeThree.MiddleCut.payRows
#print axioms TreeThree.MiddleCut.separate
#check TreeThree.MiddleCut.delayed
#print axioms TreeThree.MiddleCut.delayed
#check TreeThree.MiddleCut.afford
#print axioms TreeThree.MiddleCut.afford
#check TreeThree.MiddleCut.split
#print axioms TreeThree.MiddleCut.split
#check TreeThree.MiddleCut.many
#print axioms TreeThree.MiddleCut.many
#check TreeThree.MiddleCut.stages
#print axioms TreeThree.MiddleCut.stages
#print axioms TreeThree.MiddleCut.stopOK
#check TreeThree.MiddleCut.least
#print axioms TreeThree.MiddleCut.least
#check TreeThree.MiddleCut.last
#print axioms TreeThree.MiddleCut.last
#print axioms TreeThree.MiddleCut.never
#check TreeThree.MiddleCut.forcedAt
#print axioms TreeThree.MiddleCut.forcedAt
#check TreeThree.MiddleCut.forced
#print axioms TreeThree.MiddleCut.forced
#print axioms TreeThree.MiddleSingle.Tall.map
#print axioms TreeThree.MiddleSingle.tall
#print axioms TreeThree.MiddleSingle.lineCost
#print axioms TreeThree.MiddleSingle.lineOK
#print axioms TreeThree.MiddleSingle.lineMap
#print axioms TreeThree.MiddleSingle.lineBack
#print axioms TreeThree.MiddleSingle.Single.view
#print axioms TreeThree.MiddleSingle.expand
#print axioms TreeThree.MiddleSingle.shrinkArm
#print axioms TreeThree.MiddleSingle.shrink
#check TreeThree.MiddleSingle.reserve
#print axioms TreeThree.MiddleSingle.reserve
#print axioms TreeThree.MiddleSingle.Fill.single
#print axioms TreeThree.MiddleSingle.filler
#print axioms TreeThree.MiddleSingle.image
#print axioms TreeThree.MiddleSingle.Image.price
#print axioms TreeThree.MiddleSingle.Image.reflect
#print axioms TreeThree.MiddleSingle.Image.shield
#check TreeThree.MiddleSingle.replay
#print axioms TreeThree.MiddleSingle.replay
#check TreeThree.MiddleSingle.affordable
#print axioms TreeThree.MiddleSingle.affordable
#check TreeThree.MiddleSingle.split
#print axioms TreeThree.MiddleSingle.split
#print axioms TreeThree.MiddleSingle.armSpec
#check TreeThree.MiddleSingle.encode
#print axioms TreeThree.MiddleSingle.encode
#check TreeThree.MiddleSingle.decode
#print axioms TreeThree.MiddleSingle.decode
#check TreeThree.MiddleSingle.maximum
#print axioms TreeThree.MiddleSingle.maximum
#check TreeThree.MiddleSingle.length
#print axioms TreeThree.MiddleSingle.length
#check TreeThree.MiddleSingle.factor
#print axioms TreeThree.MiddleSingle.factor
#print axioms TreeThree.MiddleSingle.factorMax
#print axioms TreeThree.MiddleCut.enough
#check TreeThree.MiddleCut.parts
#print axioms TreeThree.MiddleCut.parts
#check TreeThree.MiddleCut.endpoint
#print axioms TreeThree.MiddleCut.endpoint
#check TreeThree.MiddleCut.factor
#print axioms TreeThree.MiddleCut.factor
#check TreeThree.MiddleCut.length
#print axioms TreeThree.MiddleCut.length
#print axioms TreeThree.OneSpare.twoSize
#check TreeThree.OneSpare.twoBack
#print axioms TreeThree.OneSpare.twoBack
#print axioms TreeThree.OneSpare.smallSon
#print axioms TreeThree.OneSpare.twoMid
#check TreeThree.OneSpare.noUnary
#print axioms TreeThree.OneSpare.noUnary
#check TreeThree.OneSpare.noTwo
#print axioms TreeThree.OneSpare.noTwo
#print axioms TreeThree.OneSpare.graftMid
#print axioms TreeThree.OneSpare.noUnaryGraft
#print axioms TreeThree.OneSpare.twoPlay
#print axioms TreeThree.OneSpare.prefixLength
#check TreeThree.OneSpare.prefixPlay
#print axioms TreeThree.OneSpare.prefixPlay
#print axioms TreeThree.OneSpare.prefixMid
#print axioms TreeThree.OneSpare.prefixAvoid
#check TreeThree.OneSpare.supply
#print axioms TreeThree.OneSpare.supply
#check TreeThree.OneSpare.actual
#print axioms TreeThree.OneSpare.actual
#print axioms TreeThree.PairStart.graftBig
#check TreeThree.PairStart.first
#print axioms TreeThree.PairStart.first
#print axioms TreeThree.PairStart.ok
#print axioms TreeThree.PairStart.compare
#print axioms TreeThree.PairStart.small
#print axioms TreeThree.PairStart.avoid
#check TreeThree.PairStart.warmSpec
#print axioms TreeThree.PairStart.warmSpec
#check TreeThree.PairStart.supply
#print axioms TreeThree.PairStart.supply
#check TreeThree.PairStart.run
#print axioms TreeThree.PairStart.run
#check TreeThree.PairStart.delayed
#print axioms TreeThree.PairStart.delayed
#check TreeThree.PairStart.split
#print axioms TreeThree.PairStart.split
#check TreeThree.PairStart.factor
#print axioms TreeThree.PairStart.factor
#check TreeThree.PairStart.scarce
#print axioms TreeThree.PairStart.scarce
#check TreeThree.PairStart.sharp
#print axioms TreeThree.PairStart.sharp
#check TreeThree.MiddleCut.replayImages
#print axioms TreeThree.MiddleCut.replayImages
#print axioms TreeThree.PairStart.supplyPrefix
#check TreeThree.PairStart.runPrefix
#print axioms TreeThree.PairStart.runPrefix
#print axioms TreeThree.LeastUpper.Above.product
#print axioms TreeThree.LeastUpper.aboveOfSlot
#print axioms TreeThree.LeastUpper.Above.avoid
#check TreeThree.LeastUpper.replay
#print axioms TreeThree.LeastUpper.replay
#print axioms TreeThree.LeastUpper.replayOfSlot
#print axioms TreeThree.LeastUpper.Domain.top
#print axioms TreeThree.LeastUpper.Game.above
#print axioms TreeThree.LeastUpper.High.map
#print axioms TreeThree.LeastUpper.high
#print axioms TreeThree.LeastUpper.literal
#print axioms TreeThree.LeastUpper.Last.orient
#print axioms TreeThree.LeastUpper.expand
#check TreeThree.LeastUpper.warm
#print axioms TreeThree.LeastUpper.warm
#print axioms TreeThree.LeastUpper.early
#print axioms TreeThree.LeastUpper.stemsPrice
#print axioms TreeThree.LeastUpper.stemsOrder
#print axioms TreeThree.LeastUpper.stemsPlay
#print axioms TreeThree.LeastUpper.payRows
#print axioms TreeThree.LeastUpper.between
#print axioms TreeThree.LeastUpper.shrink
#print axioms TreeThree.LeastUpper.reserve
#print axioms TreeThree.LeastUpper.Output.last
#print axioms TreeThree.LeastUpper.separate
#print axioms TreeThree.LeastUpper.delayed
#print axioms TreeThree.LeastUpper.afford
#check TreeThree.LeastUpper.split
#print axioms TreeThree.LeastUpper.split
#print axioms TreeThree.LeastUpper.lastEq
#print axioms TreeThree.LeastUpper.pairsEq
#print axioms TreeThree.LeastUpper.fixedTransfer
#check TreeThree.LeastUpper.fixedMaximum
#print axioms TreeThree.LeastUpper.fixedMaximum
#check TreeThree.LeastUpper.length
#print axioms TreeThree.LeastUpper.length
#print axioms TreeThree.OneCover.change
#print axioms TreeThree.OneCover.Change.price
#print axioms TreeThree.OneCover.Change.reflect
#check TreeThree.OneCover.replay
#print axioms TreeThree.OneCover.replay
#print axioms TreeThree.OneCover.Class.top
#print axioms TreeThree.OneCover.Class.above
#print axioms TreeThree.OneCover.Class.start
#print axioms TreeThree.OneCover.enough
#check TreeThree.OneCover.exclude
#print axioms TreeThree.OneCover.exclude
#check TreeThree.OneCover.opening
#print axioms TreeThree.OneCover.opening
#print axioms TreeThree.OneCover.rest
#check TreeThree.OneCover.reduce
#print axioms TreeThree.OneCover.reduce
#print axioms TreeThree.OneCover.chain
#print axioms TreeThree.OneCover.fixed
#check TreeThree.OneCover.row
#print axioms TreeThree.OneCover.row
#check TreeThree.OneCover.length
#print axioms TreeThree.OneCover.length
#print axioms TreeThree.OneCover.first
#print axioms TreeThree.OneCover.nextClass
#check TreeThree.OneCover.twoRows
#print axioms TreeThree.OneCover.twoRows
#check TreeThree.OneCover.twoLength
#print axioms TreeThree.OneCover.twoLength
#print axioms TreeThree.UpperSteps.afterOf
#check TreeThree.UpperSteps.actual
#print axioms TreeThree.UpperSteps.actual
#print axioms TreeThree.UpperSteps.base
#print axioms TreeThree.UpperSteps.above
#print axioms TreeThree.UpperSteps.domain
#print axioms TreeThree.UpperSteps.childOver
#print axioms TreeThree.UpperSteps.unary
#print axioms TreeThree.UpperSteps.deep
#check TreeThree.UpperSteps.choices
#print axioms TreeThree.UpperSteps.choices
#print axioms TreeThree.UpperSteps.thinBase
#print axioms TreeThree.UpperSteps.Thin.more
#print axioms TreeThree.UpperSteps.thinDomain
#print axioms TreeThree.UpperSteps.Thin.step
#check TreeThree.UpperSteps.thinOrder
#print axioms TreeThree.UpperSteps.thinOrder
#check TreeThree.UpperSteps.thinOpt
#print axioms TreeThree.UpperSteps.thinOpt
#print axioms TreeThree.UpperSteps.low
#print axioms TreeThree.UpperSteps.lowFork
#print axioms TreeThree.UpperSteps.leafCase
#print axioms TreeThree.UpperSteps.edgeCase
#print axioms TreeThree.UpperSteps.sideCase
#print axioms TreeThree.UpperSteps.sizes
#print axioms TreeThree.UpperSteps.separate
#print axioms TreeThree.UpperSteps.avoid
#print axioms TreeThree.UpperSteps.inGame
#check TreeThree.UpperSteps.rows
#print axioms TreeThree.UpperSteps.rows
#print axioms TreeThree.UpperSteps.termFixed
#check TreeThree.UpperSteps.longer
#print axioms TreeThree.UpperSteps.longer
#check TreeThree.UpperSteps.openAfter
#print axioms TreeThree.UpperSteps.openAfter
#check TreeThree.UpperSteps.stages
#print axioms TreeThree.UpperSteps.stages
#check TreeThree.UpperSteps.fourth
#print axioms TreeThree.UpperSteps.fourth
#check TreeThree.UpperSteps.fourthCost
#print axioms TreeThree.UpperSteps.fourthCost
#check TreeThree.UpperSteps.uppercase
#print axioms TreeThree.UpperSteps.uppercase
#print axioms TreeThree.SideSteps.shallowBase
#print axioms TreeThree.SideSteps.shallowDomain
#print axioms TreeThree.SideSteps.hasSide
#print axioms TreeThree.SideSteps.branchBase
#print axioms TreeThree.SideSteps.branchDomain
#check TreeThree.SideSteps.front
#print axioms TreeThree.SideSteps.front
#print axioms TreeThree.SideSteps.tipCost
#print axioms TreeThree.SideSteps.one
#print axioms TreeThree.SideSteps.two
#print axioms TreeThree.SideSteps.enters
#print axioms TreeThree.SideSteps.tipsOrder
#check TreeThree.SideSteps.allTips
#print axioms TreeThree.SideSteps.allTips
#check TreeThree.SideSteps.alternatives
#print axioms TreeThree.SideSteps.alternatives
#print axioms TreeThree.SideSteps.smallSide
#print axioms TreeThree.SideSteps.bigOf
#print axioms TreeThree.SideSteps.sideBig
#print axioms TreeThree.SideSteps.edgeBig
#print axioms TreeThree.SideSteps.forkBig
#print axioms TreeThree.SideSteps.tripleBig
#print axioms TreeThree.SideSteps.bareTwo
#print axioms TreeThree.SideSteps.bareThree
#print axioms TreeThree.SideSteps.bareOrder
#print axioms TreeThree.SideSteps.bareClass
#check TreeThree.SideSteps.bareRow
#print axioms TreeThree.SideSteps.bareRow
#print axioms TreeThree.SideSteps.noFork
#print axioms TreeThree.SideSteps.extra
#print axioms TreeThree.SideSteps.termGood
#check TreeThree.SideSteps.longer
#print axioms TreeThree.SideSteps.longer
#print axioms TreeThree.SideSteps.restrict
#print axioms TreeThree.SideSteps.choose
#check TreeThree.SideSteps.first
#print axioms TreeThree.SideSteps.first
#print axioms TreeThree.SideSteps.nonemptyEq
#check TreeThree.SideSteps.peel
#print axioms TreeThree.SideSteps.peel
#check TreeThree.SideSteps.stages
#print axioms TreeThree.SideSteps.stages
#check TreeThree.SideSteps.fifth
#print axioms TreeThree.SideSteps.fifth
#print axioms TreeThree.SideSteps.pairRow
#check TreeThree.SideSteps.length
#print axioms TreeThree.SideSteps.length
#check TreeThree.SideSteps.fifthCost
#print axioms TreeThree.SideSteps.fifthCost
#check TreeThree.SideSteps.uppercase
#print axioms TreeThree.SideSteps.uppercase
#print axioms TreeThree.SingleSide.edgeBase
#print axioms TreeThree.SingleSide.domain
#print axioms TreeThree.SingleSide.mono
#check TreeThree.SingleSide.view
#print axioms TreeThree.SingleSide.view
#print axioms TreeThree.SingleSide.price
#print axioms TreeThree.SingleSide.either
#print axioms TreeThree.SingleSide.rayOf
#check TreeThree.SingleSide.form
#print axioms TreeThree.SingleSide.form
#check TreeThree.SingleSide.order
#print axioms TreeThree.SingleSide.order
#print axioms TreeThree.SingleSide.distinct
#print axioms TreeThree.SingleSide.deep
#print axioms TreeThree.SingleSide.covered
#check TreeThree.SingleSide.classOf
#print axioms TreeThree.SingleSide.classOf
#print axioms TreeThree.SingleSide.opp
#print axioms TreeThree.SingleSide.nextGame
#check TreeThree.SingleSide.start
#print axioms TreeThree.SingleSide.start
#check TreeThree.SingleSide.split
#print axioms TreeThree.SingleSide.split
#check TreeThree.SingleSide.length
#print axioms TreeThree.SingleSide.length
#print axioms TreeThree.SingleSide.asGame
#check TreeThree.SingleSide.choose
#print axioms TreeThree.SingleSide.choose
#print axioms TreeThree.FivePair.existsLength
#check TreeThree.FivePair.spec
#print axioms TreeThree.FivePair.spec
#print axioms TreeThree.FivePair.total
#check TreeThree.FivePair.stages
#print axioms TreeThree.FivePair.stages
#print axioms TreeThree.FivePair.mono
#check TreeThree.FivePair.product
#print axioms TreeThree.FivePair.product
#check TreeThree.FivePair.factor
#print axioms TreeThree.FivePair.factor
#print axioms TreeThree.SingleSide.productOf
#print axioms TreeThree.SingleSide.prior
#print axioms TreeThree.SingleSide.future
#print axioms TreeThree.SingleSide.replace
#check TreeThree.SingleSide.attain
#print axioms TreeThree.SingleSide.attain
#check TreeThree.SingleSide.sixthSeventh
#print axioms TreeThree.SingleSide.sixthSeventh
#check TreeThree.SingleSide.rows
#print axioms TreeThree.SingleSide.rows
#print axioms TreeThree.SingleSide.pairCost
#check TreeThree.SingleSide.uppercase
#print axioms TreeThree.SingleSide.uppercase
#print axioms TreeThree.StrictSeeds.select
#check TreeThree.StrictSeeds.oneOf
#print axioms TreeThree.StrictSeeds.oneOf
#print axioms TreeThree.StrictSeeds.size
#print axioms TreeThree.StrictSeeds.valid
#print axioms TreeThree.StrictSeeds.below
#print axioms TreeThree.StrictSeeds.cover
#print axioms TreeThree.StrictSeeds.sorted
#check TreeThree.StrictSeeds.opening
#print axioms TreeThree.StrictSeeds.opening
#print axioms TreeThree.StrictSeeds.lowerBound
#print axioms TreeThree.StrictSeeds.distinct
#check TreeThree.StrictSeeds.unique
#print axioms TreeThree.StrictSeeds.unique
#check TreeThree.StrictSeeds.legal
#print axioms TreeThree.StrictSeeds.legal
#check TreeThree.StrictSeeds.count
#print axioms TreeThree.StrictSeeds.count
#check TreeThree.StrictSeeds.occurs
#print axioms TreeThree.StrictSeeds.occurs
#print axioms TreeThree.StrictSeeds.tripleSize
#print axioms TreeThree.StrictSeeds.childSize
#print axioms TreeThree.StrictSeeds.extendsSpike
#print axioms TreeThree.StrictSeeds.tripleBig
#print axioms TreeThree.StrictSeeds.childHit
#check TreeThree.StrictSeeds.onlySpike
#print axioms TreeThree.StrictSeeds.onlySpike
#check TreeThree.StrictSeeds.recognize
#print axioms TreeThree.StrictSeeds.recognize
#print axioms TreeThree.InsideTerminal.depth
#print axioms TreeThree.InsideTerminal.price
#print axioms TreeThree.InsideTerminal.slots
#print axioms TreeThree.InsideTerminal.sizes
#print axioms TreeThree.InsideTerminal.simple
#print axioms TreeThree.InsideTerminal.reflect
#print axioms TreeThree.InsideTerminal.fee
#print axioms TreeThree.InsideTerminal.children
#check TreeThree.InsideTerminal.back
#print axioms TreeThree.InsideTerminal.back
#print axioms TreeThree.Inside.down
#print axioms TreeThree.Inside.Safe.node
#print axioms TreeThree.Inside.Clear.node
#print axioms TreeThree.Inside.wordSize
#print axioms TreeThree.Inside.markerSizes
#print axioms TreeThree.Inside.Clear.small
#print axioms TreeThree.Inside.Clear.least
#print axioms TreeThree.Inside.doubleEdge
#print axioms TreeThree.Inside.combSafe
#print axioms TreeThree.Inside.Clear.terminal
#print axioms TreeThree.Inside.guardBig
#check TreeThree.InsideRay.compile
#print axioms TreeThree.InsideRay.compile
#check TreeThree.InsideGroup.compile
#print axioms TreeThree.InsideGroup.compile
#print axioms TreeThree.Inside.sideSize
#print axioms TreeThree.Inside.tagSize
#print axioms TreeThree.Inside.labelSize
#print axioms TreeThree.Inside.identity
#print axioms TreeThree.Inside.tiny
#print axioms TreeThree.Inside.Safe.fork
#print axioms TreeThree.Inside.safeLabel
#print axioms TreeThree.Inside.bigLabel
#print axioms TreeThree.Inside.unpad
#check TreeThree.Inside.labelBack
#print axioms TreeThree.Inside.labelBack
#print axioms TreeThree.Inside.bundle
#print axioms TreeThree.Inside.swap
#check TreeThree.Inside.choose
#print axioms TreeThree.Inside.choose
#print axioms TreeThree.Inside.Image.valid
#check TreeThree.Inside.Image.bound
#print axioms TreeThree.Inside.Image.bound
#print axioms TreeThree.Inside.Mark.map
#print axioms TreeThree.Inside.Image.large
#print axioms TreeThree.Inside.Image.exclude
#print axioms TreeThree.Inside.Image.reflect
#check TreeThree.Inside.Image.back
#print axioms TreeThree.Inside.Image.back
#print axioms TreeThree.Inside.copiesLen
#print axioms TreeThree.Inside.copiesMem
#print axioms TreeThree.Inside.copiesPlay
#check TreeThree.Inside.replay
#print axioms TreeThree.Inside.replay
#print axioms TreeThree.InsideWarm.wideSize
#print axioms TreeThree.InsideWarm.slots
#print axioms TreeThree.InsideWarm.deny
#print axioms TreeThree.InsideWarm.alignOnly
#print axioms TreeThree.InsideWarm.recovery
#print axioms TreeThree.InsideWarm.noTriple
#print axioms TreeThree.InsideWarm.markedWide
#print axioms TreeThree.InsideWarm.wideBig
#print axioms TreeThree.InsideWarm.warmPlay
#print axioms TreeThree.InsideWarm.warmSpec
#print axioms TreeThree.InsideWarm.noTwoLong
#print axioms TreeThree.InsideWarm.warmAvoid
#print axioms TreeThree.InsideWarm.variableRow
#print axioms TreeThree.InsideWarm.markers
#print axioms TreeThree.InsideWarm.exclusions
#print axioms TreeThree.InsideWarm.firstPlay
#print axioms TreeThree.InsideWarm.rowMarked
#print axioms TreeThree.InsideWarm.firstSpec
#print axioms TreeThree.InsideWarm.firstAvoid
#print axioms TreeThree.InsideWarm.fixedPlay
#check TreeThree.InsideWarm.supply
#print axioms TreeThree.InsideWarm.supply
#print axioms TreeThree.Inside.available
#check TreeThree.Inside.improve
#print axioms TreeThree.Inside.improve
#check TreeThree.Inside.strictFirst
#print axioms TreeThree.Inside.strictFirst
#print axioms TreeThree.Inside.nonempty
#check TreeThree.Inside.first
#print axioms TreeThree.Inside.first
#check TreeThree.Inside.omitted
#print axioms TreeThree.Inside.omitted
#check TreeThree.Inside.rest
#print axioms TreeThree.Inside.rest
#check TreeThree.Inside.after
#print axioms TreeThree.Inside.after
#check TreeThree.Inside.length
#print axioms TreeThree.Inside.length
#check TreeThree.Inside.firstFixed
#print axioms TreeThree.Inside.firstFixed
#print axioms TreeThree.Inside.eighthSize
#check TreeThree.Inside.three
#print axioms TreeThree.Inside.three
#check TreeThree.Inside.uppercase
#print axioms TreeThree.Inside.uppercase
#print axioms TreeThree.InsideNext.orient
#check TreeThree.InsideNext.full
#print axioms TreeThree.InsideNext.full
#check TreeThree.InsideNext.price
#print axioms TreeThree.InsideNext.price
#check TreeThree.InsideDepth.enough
#print axioms TreeThree.InsideDepth.enough
#check TreeThree.InsideDepth.continuation
#print axioms TreeThree.InsideDepth.continuation
#print axioms TreeThree.InsideDepth.ceiling
#print axioms TreeThree.InsideDepth.fits
#print axioms TreeThree.InsideDepth.funds
#print axioms TreeThree.InsideDepth.bounded
#check TreeThree.InsideDepth.allFunds
#print axioms TreeThree.InsideDepth.allFunds
#check TreeThree.InsideDepth.Full.cost
#print axioms TreeThree.InsideDepth.Full.cost
#check TreeThree.InsideDepth.Full.middle
#print axioms TreeThree.InsideDepth.Full.middle
#print axioms TreeThree.InsideDepth.Full.existsTree
#print axioms TreeThree.InsideDepth.witnessMono
#check TreeThree.InsideDepth.contains
#print axioms TreeThree.InsideDepth.contains
#check TreeThree.InsideDepth.middle
#print axioms TreeThree.InsideDepth.middle
#check TreeThree.InsideDepth.fixed
#print axioms TreeThree.InsideDepth.fixed
#check TreeThree.InsideDepth.five
#print axioms TreeThree.InsideDepth.five
#check TreeThree.InsideDepth.uppercase
#print axioms TreeThree.InsideDepth.uppercase
#check TreeThree.InsideDepth.inAll
#print axioms TreeThree.InsideDepth.inAll
#print axioms TreeThree.FanCut.bushIn
#check TreeThree.FanCut.bound
#print axioms TreeThree.FanCut.bound
#print axioms TreeThree.FanCut.chargeBase
#print axioms TreeThree.FanCut.stateCharge
#print axioms TreeThree.FanChart.degree
#print axioms TreeThree.FanChart.compact
#print axioms TreeThree.FanChart.load
#print axioms TreeThree.FanChart.read
#print axioms TreeThree.FanChart.paid
#print axioms TreeThree.FanCut.rateRoom
#print axioms TreeThree.FanCut.peel
#print axioms TreeThree.FanCut.Low.up
#print axioms TreeThree.FanCut.Low.pad
#print axioms TreeThree.FanCut.allowed
#print axioms TreeThree.FanCut.dMono
#print axioms TreeThree.FanCut.price
#print axioms TreeThree.FanCut.dSize
#print axioms TreeThree.FanCut.dive
#print axioms TreeThree.FanCut.own
#print axioms TreeThree.FanCut.back
#print axioms TreeThree.FanCut.lower
#print axioms TreeThree.FanCut.towerPays
#print axioms TreeThree.FanCut.compileAt
#print axioms TreeThree.FanCut.compile
#print axioms TreeThree.FanCut.biggerStar
#print axioms TreeThree.FanCut.elongated
#print axioms TreeThree.FanCut.middleClass
#print axioms TreeThree.FanCut.firstClass
#print axioms TreeThree.FanCut.lowerClass
#print axioms TreeThree.FanCut.upperClass
#print axioms TreeThree.FanCut.belowClosed
#print axioms TreeThree.FanCut.recurrence
#print axioms TreeThree.FanCut.levels
#print axioms TreeThree.FanCut.single
#print axioms TreeThree.FanCut.pairLevels
#print axioms TreeThree.FanCut.restLevels
#print axioms TreeThree.FanCut.stateSound
#check TreeThree.FanCut.code
#print axioms TreeThree.FanCut.code
#check TreeThree.FanCut.pay
#print axioms TreeThree.FanCut.pay
#check TreeThree.FanCut.exactSingle
#print axioms TreeThree.FanCut.exactSingle
#check TreeThree.FanCut.exactPair
#print axioms TreeThree.FanCut.exactPair
#check TreeThree.FanCut.exactRest
#print axioms TreeThree.FanCut.exactRest
#print axioms TreeThree.FanCut.rowIn
#print axioms TreeThree.FanCut.rowEnd
#print axioms TreeThree.FanCut.rowOut
#print axioms TreeThree.FanCut.highSlot
#print axioms TreeThree.FanCut.takeSlots
#print axioms TreeThree.FanCut.frameSafe
#print axioms TreeThree.FanCut.frameMatch
#print axioms TreeThree.FanCut.frameLow
#print axioms TreeThree.FanCut.frameSize
#print axioms TreeThree.FanCut.frameContains
#print axioms TreeThree.FanCut.headerLow
#print axioms TreeThree.FanCut.headerRank
#print axioms TreeThree.FanCut.headerReflect
#print axioms TreeThree.FanCut.headerExact
#print axioms TreeThree.FanCut.headerSize
#print axioms TreeThree.FanCut.TrioTest.map
#print axioms TreeThree.FanCut.hit
#print axioms TreeThree.FanCut.packedEq
#print axioms TreeThree.FanCut.height
#print axioms TreeThree.FanCut.ideal
#print axioms TreeThree.FanCut.Level.ofReal
#print axioms TreeThree.FanCut.familyHit
#print axioms TreeThree.FanCut.lowLeaf
#print axioms TreeThree.FanCut.lowGraft
#print axioms TreeThree.FanCut.lowD
#print axioms TreeThree.FanCut.bumpLow
#print axioms TreeThree.FanCut.bumpWide
#print axioms TreeThree.FanCut.bumpStrict
#print axioms TreeThree.FanCut.bumpIn
#print axioms TreeThree.FanCut.bumpSize
#print axioms TreeThree.FanCut.baseLow
#print axioms TreeThree.FanCut.baseIn
#print axioms TreeThree.FanCut.baseChild
#print axioms TreeThree.FanCut.baseSize
#print axioms TreeThree.FanCut.splitMono
#print axioms TreeThree.FanCut.shrink
#print axioms TreeThree.FanCut.through
#print axioms TreeThree.FanCut.belowPacked
#print axioms TreeThree.FanCut.edgePacked
#print axioms TreeThree.FanCut.underPair
#print axioms TreeThree.FanCut.extendLevel
#print axioms TreeThree.FanCut.fullBlock
#check TreeThree.FanCut.forced
#print axioms TreeThree.FanCut.forced
#check TreeThree.FanCut.mandatory
#print axioms TreeThree.FanCut.mandatory
#print axioms TreeThree.FanCut.Served.cost
#print axioms TreeThree.FanCut.served
#print axioms TreeThree.FanCut.servedPlain
#print axioms TreeThree.FanCut.Served.align
#print axioms TreeThree.FanCut.affordable
#print axioms TreeThree.FanCut.codingPrice
#print axioms TreeThree.FanCut.replaceRow
#check TreeThree.FanCut.fixedRow
#print axioms TreeThree.FanCut.fixedRow
#check TreeThree.FanCut.pairRow
#print axioms TreeThree.FanCut.pairRow
#print axioms TreeThree.FanCut.Written.reflect
#print axioms TreeThree.FanCut.assignSubset
#print axioms TreeThree.FanCut.noEdgeFits
#print axioms TreeThree.FanCut.regularSmall
#print axioms TreeThree.FanCut.nonleafBound
#print axioms TreeThree.FanCut.regularFull
#print axioms TreeThree.FanCut.replay
#check TreeThree.FanCut.five
#print axioms TreeThree.FanCut.five
#check TreeThree.FanCut.uppercase
#print axioms TreeThree.FanCut.uppercase
#print axioms TreeThree.AfterSpike.raised
#print axioms TreeThree.AfterSpike.armsPlay
#check TreeThree.AfterSpike.Render.back
#print axioms TreeThree.AfterSpike.Render.back
#print axioms TreeThree.AfterSpike.spikeBig
#print axioms TreeThree.AfterSpike.spikeSize
#print axioms TreeThree.AfterSpike.spikeBox
#print axioms TreeThree.AfterSpike.boxSize
#print axioms TreeThree.AfterSpike.boxBig
#print axioms TreeThree.AfterSpike.stopBox
#print axioms TreeThree.AfterSpike.Mark.upward
#print axioms TreeThree.AfterSpike.stopWarm
#print axioms TreeThree.AfterSpike.position
#check TreeThree.AfterSpike.allNine
#print axioms TreeThree.AfterSpike.allNine
#check TreeThree.AfterSpike.uppercase
#print axioms TreeThree.AfterSpike.uppercase
#print axioms TreeThree.AfterSpike.entered
#print axioms TreeThree.AfterSpike.Reach.low
#print axioms TreeThree.AfterSpike.stoppedBelow
#print axioms TreeThree.AfterSpike.freeRow
#print axioms TreeThree.AfterSpike.Gate.blocked
#check TreeThree.AfterSpike.threeEleven
#print axioms TreeThree.AfterSpike.threeEleven
#check TreeThree.AfterSpike.allEleven
#print axioms TreeThree.AfterSpike.allEleven
#check TreeThree.AfterSpike.uppercaseNext
#print axioms TreeThree.AfterSpike.uppercaseNext
#check TreeThree.AfterSpike.guardFillers
#print axioms TreeThree.AfterSpike.guardFillers
#check TreeThree.AfterSpike.threeFourteen
#print axioms TreeThree.AfterSpike.threeFourteen
#check TreeThree.AfterSpike.allFourteen
#print axioms TreeThree.AfterSpike.allFourteen
#check TreeThree.AfterSpike.uppercaseSector
#print axioms TreeThree.AfterSpike.uppercaseSector
#check TreeThree.AfterSpike.threeFifteen
#print axioms TreeThree.AfterSpike.threeFifteen
#check TreeThree.AfterSpike.allFifteen
#print axioms TreeThree.AfterSpike.allFifteen
#check TreeThree.AfterSpike.uppercaseTerminal
#print axioms TreeThree.AfterSpike.uppercaseTerminal
#print axioms TreeThree.AfterSpike.fifteenthSize
#print axioms TreeThree.AfterSpike.firstEightFixed
#print axioms TreeThree.AfterSpike.terminalTen
#check TreeThree.AfterSpike.upperTwo
#print axioms TreeThree.AfterSpike.upperTwo
#check TreeThree.AfterSpike.eightStart
#print axioms TreeThree.AfterSpike.eightStart
#print axioms TreeThree.AfterSpike.exactSlot
#check TreeThree.AfterSpike.terminalRowLength
#print axioms TreeThree.AfterSpike.terminalRowLength
#print axioms TreeThree.AfterSpike.Terminal.growBranch
#print axioms TreeThree.AfterSpike.Terminal.childGrow
#print axioms TreeThree.AfterSpike.Terminal.two
#check TreeThree.AfterSpike.terminalCovers
#print axioms TreeThree.AfterSpike.terminalCovers
#print axioms TreeThree.AfterSpike.Terminal.Room.copy
#print axioms TreeThree.AfterSpike.Terminal.Room.upward
#print axioms TreeThree.AfterSpike.Terminal.Room.lower
#print axioms TreeThree.AfterSpike.Terminal.denyExtra
#print axioms TreeThree.AfterSpike.Terminal.denyRaised
#print axioms TreeThree.AfterSpike.Terminal.Room.extraTip
#print axioms TreeThree.AfterSpike.Terminal.Room.raiseOne
#print axioms TreeThree.AfterSpike.Terminal.shortRaise
#print axioms TreeThree.AfterSpike.Terminal.branchAlt
#print axioms TreeThree.AfterSpike.Terminal.widths
#print axioms TreeThree.AfterSpike.Terminal.full
#print axioms TreeThree.AfterSpike.Terminal.graftRoom
#print axioms TreeThree.AfterSpike.Terminal.graftGrow
#print axioms TreeThree.AfterSpike.Terminal.noSmallRoot
#print axioms TreeThree.AfterSpike.Terminal.binaryNext
#print axioms TreeThree.AfterSpike.Terminal.fullNext
#print axioms TreeThree.AfterSpike.Terminal.fullTwo
#check TreeThree.AfterSpike.terminalCut
#print axioms TreeThree.AfterSpike.terminalCut
#print axioms TreeThree.AfterSpike.TopTail.source
#print axioms TreeThree.AfterSpike.TopImage.info
#print axioms TreeThree.AfterSpike.TopImage.back
#print axioms TreeThree.AfterSpike.replayTop
#check TreeThree.AfterSpike.eighthPair
#print axioms TreeThree.AfterSpike.eighthPair
#print axioms TreeThree.AfterSpike.topTailPair
#print axioms TreeThree.AfterSpike.TopTail.view
#print axioms TreeThree.AfterSpike.topTailFixed
#print axioms TreeThree.AfterSpike.eighthOptions
#check TreeThree.AfterSpike.eighthSupply
#print axioms TreeThree.AfterSpike.eighthSupply
#check TreeThree.AfterSpike.terminalFill
#print axioms TreeThree.AfterSpike.terminalFill
#print axioms TreeThree.AfterSpike.TopTail.remains
#print axioms TreeThree.AfterSpike.reachBack
#print axioms TreeThree.AfterSpike.LastSlot.guard
#print axioms TreeThree.AfterSpike.LastSlot.replay
#check TreeThree.AfterSpike.terminalLength
#print axioms TreeThree.AfterSpike.terminalLength
#check TreeThree.AfterSpike.LastSlot.move
#print axioms TreeThree.AfterSpike.LastSlot.move
#print axioms TreeThree.AfterSpike.LastSlot.protect
#print axioms TreeThree.AfterSpike.LastSlot.affordable
#check TreeThree.AfterSpike.terminalSplit
#print axioms TreeThree.AfterSpike.terminalSplit
#check TreeThree.AfterSpike.terminalTrim
#print axioms TreeThree.AfterSpike.terminalTrim
#print axioms TreeThree.AfterSpike.twelfthSize
#print axioms TreeThree.AfterSpike.thirteenthSize
#print axioms TreeThree.AfterSpike.fourteenthSize
#print axioms TreeThree.AfterSpike.firstSevenFixed
#print axioms TreeThree.AfterSpike.sectorNine
#print axioms TreeThree.AfterSpike.Pivot.wait
#print axioms TreeThree.AfterSpike.Pivot.allow
#print axioms TreeThree.AfterSpike.Moved.live
#print axioms TreeThree.AfterSpike.Pivot.affordable
#print axioms TreeThree.AfterSpike.chooseFifth
#print axioms TreeThree.AfterSpike.chooseSixth
#print axioms TreeThree.AfterSpike.Pivot.move
#check TreeThree.AfterSpike.Pivot.cut
#print axioms TreeThree.AfterSpike.Pivot.cut
#print axioms TreeThree.AfterSpike.growMarkers
#print axioms TreeThree.AfterSpike.growLarger
#print axioms TreeThree.AfterSpike.downFour
#print axioms TreeThree.AfterSpike.downFive
#print axioms TreeThree.AfterSpike.downSix
#print axioms TreeThree.AfterSpike.sectorFour
#print axioms TreeThree.AfterSpike.sectorFive
#print axioms TreeThree.AfterSpike.sectorSix
#check TreeThree.AfterSpike.sectorExtend
#print axioms TreeThree.AfterSpike.sectorExtend
#check TreeThree.AfterSpike.restoreScore
#print axioms TreeThree.AfterSpike.restoreScore
#check TreeThree.AfterSpike.sectorLength
#print axioms TreeThree.AfterSpike.sectorLength
#print axioms TreeThree.AfterSpike.firstLimit
#check TreeThree.AfterSpike.sectorLimit
#print axioms TreeThree.AfterSpike.sectorLimit
#print axioms TreeThree.AfterSpike.upperStart
#check TreeThree.AfterSpike.sevenStart
#print axioms TreeThree.AfterSpike.sevenStart
#print axioms TreeThree.AfterSpike.Pivot.shift
#print axioms TreeThree.AfterSpike.Moved.info
#print axioms TreeThree.AfterSpike.Moved.back
#print axioms TreeThree.AfterSpike.banSuffix
#check TreeThree.AfterSpike.fifthAndSixth
#print axioms TreeThree.AfterSpike.fifthAndSixth
#check TreeThree.AfterSpike.whole
#print axioms TreeThree.AfterSpike.whole
#print axioms TreeThree.AfterSpike.Sector.control
#check TreeThree.AfterSpike.Sector.phase
#print axioms TreeThree.AfterSpike.Sector.phase
#print axioms TreeThree.AfterSpike.Extra.up
#print axioms TreeThree.AfterSpike.Extra.down
#print axioms TreeThree.AfterSpike.Extra.cheap
#check TreeThree.AfterSpike.Sector.delay
#print axioms TreeThree.AfterSpike.Sector.delay
#print axioms TreeThree.AfterSpike.Pivot.low
#print axioms TreeThree.AfterSpike.Pivot.steady
#print axioms TreeThree.AfterSpike.Moved.reject
#print axioms TreeThree.AfterSpike.Pivot.translate
#print axioms TreeThree.AfterSpike.Pivot.play
#print axioms TreeThree.AfterSpike.markersCheap
#print axioms TreeThree.AfterSpike.largerCheap
#print axioms TreeThree.AfterSpike.Within.weaken
#print axioms TreeThree.AfterSpike.supplyPrepend
#print axioms TreeThree.AfterSpike.fifthAllowed
#print axioms TreeThree.AfterSpike.sixthAllowed
#print axioms TreeThree.AfterSpike.upperPair
#print axioms TreeThree.AfterSpike.upperAfterMT
#print axioms TreeThree.AfterSpike.upperCancel
#check TreeThree.AfterSpike.sevenSupply
#print axioms TreeThree.AfterSpike.sevenSupply
#print axioms TreeThree.AfterSpike.upperPacket
#check TreeThree.AfterSpike.seventh
#print axioms TreeThree.AfterSpike.seventh
#print axioms TreeThree.AfterSpike.Sector.closed
#print axioms TreeThree.AfterSpike.Sector.exposed
#check TreeThree.AfterSpike.Sector.split
#print axioms TreeThree.AfterSpike.Sector.split
#print axioms TreeThree.AfterSpike.supplyAfterFive
#print axioms TreeThree.AfterSpike.supplyAfterFour
#print axioms TreeThree.AfterSpike.earlyChoice
#print axioms TreeThree.AfterSpike.Within.arms
#print axioms TreeThree.AfterSpike.Within.lift
#print axioms TreeThree.AfterSpike.Sector.shrink
#print axioms TreeThree.AfterSpike.SectorArm.notPack
#check TreeThree.AfterSpike.sectorWide
#print axioms TreeThree.AfterSpike.sectorWide
#print axioms TreeThree.AfterSpike.sectorVariables
#print axioms TreeThree.AfterSpike.tenthSize
#print axioms TreeThree.AfterSpike.eleventhSize
#check TreeThree.AfterSpike.firstFour
#print axioms TreeThree.AfterSpike.firstFour
#check TreeThree.AfterSpike.firstFourFixed
#print axioms TreeThree.AfterSpike.firstFourFixed
#print axioms TreeThree.AfterSpike.six
#check TreeThree.AfterSpike.Gate.affordable
#print axioms TreeThree.AfterSpike.Gate.affordable
#check TreeThree.AfterSpike.firstReach
#print axioms TreeThree.AfterSpike.firstReach
#print axioms TreeThree.AfterSpike.CutAt.limit
#print axioms TreeThree.AfterSpike.Small.below
#check TreeThree.AfterSpike.cutAt
#print axioms TreeThree.AfterSpike.cutAt
#check TreeThree.AfterSpike.fillers
#print axioms TreeThree.AfterSpike.fillers
#check TreeThree.AfterSpike.openSlot
#print axioms TreeThree.AfterSpike.openSlot
#print axioms TreeThree.AfterSpike.squareFromDelay
#print axioms TreeThree.AfterSpike.nextFromDelay
#print axioms TreeThree.AfterSpike.placed
#print axioms TreeThree.AfterSpike.squarePlaced
#print axioms TreeThree.AfterSpike.Over.map
#print axioms TreeThree.AfterSpike.Over.down
#print axioms TreeThree.AfterSpike.Over.ban
#print axioms TreeThree.AfterSpike.High.down
#print axioms TreeThree.AfterSpike.High.map
#print axioms TreeThree.AfterSpike.wide
#check TreeThree.AfterSpike.longDelay
#print axioms TreeThree.AfterSpike.longDelay
#print axioms TreeThree.AfterSpike.afterSquare
#check TreeThree.AfterSpike.delayStart
#print axioms TreeThree.AfterSpike.delayStart
#check TreeThree.AfterSpike.delayLength
#print axioms TreeThree.AfterSpike.delayLength
#check TreeThree.AfterSpike.moveHigh
#print axioms TreeThree.AfterSpike.moveHigh
#print axioms TreeThree.AfterSpike.reserveSize
#check TreeThree.AfterSpike.Gate.wait
#print axioms TreeThree.AfterSpike.Gate.wait
#print axioms TreeThree.AfterSpike.Gate.allow
#print axioms TreeThree.AfterSpike.Shift.live
#print axioms TreeThree.AfterSpike.Gate.translate
#print axioms TreeThree.AfterSpike.Gate.play
#print axioms TreeThree.AfterSpike.Gate.shift
#print axioms TreeThree.AfterSpike.Shift.info
#print axioms TreeThree.AfterSpike.Shift.back
#print axioms TreeThree.AfterSpike.Shift.reject
#check TreeThree.AfterSpike.highSupply
#print axioms TreeThree.AfterSpike.highSupply
#print axioms TreeThree.AfterSpike.unaryArm
#print axioms TreeThree.AfterSpike.branchArm
#check TreeThree.AfterSpike.trim
#print axioms TreeThree.AfterSpike.trim
#print axioms TreeThree.AfterSpike.clear
#print axioms TreeThree.AfterSpike.change
#print axioms TreeThree.AfterSpike.Change.valid
#print axioms TreeThree.AfterSpike.Change.cost
#print axioms TreeThree.AfterSpike.Change.excludes
#print axioms TreeThree.AfterSpike.Change.back
#print axioms TreeThree.AfterSpikeCode.depth
#print axioms TreeThree.AfterSpikeCode.price
#print axioms TreeThree.AfterSpikeCode.coords
#print axioms TreeThree.AfterSpikeCode.reflect
#print axioms TreeThree.AfterSpikeCode.misses
#print axioms TreeThree.AfterSpikeCode.simple
#print axioms TreeThree.AfterSpikeCode.onePrice
#print axioms TreeThree.AfterSpikeCode.oneReflect
#print axioms TreeThree.AfterSpikeCode.noAbove
#print axioms TreeThree.AfterSpikeCode.oneArm
#print axioms TreeThree.AfterSpikeCode.payload
#print axioms TreeThree.AfterSpikeCode.terminal
#check TreeThree.AfterSpike.defeat
#print axioms TreeThree.AfterSpike.defeat
#print axioms TreeThree.AfterSpike.graftCase
#print axioms TreeThree.AfterSpike.yLift
#print axioms TreeThree.AfterSpike.kSafe
#print axioms TreeThree.AfterSpike.doubleCase
#print axioms TreeThree.AfterSpike.excludeSeed
#print axioms TreeThree.AfterSpike.small
#check TreeThree.AfterSpike.common
#print axioms TreeThree.AfterSpike.common
#check TreeThree.AfterSpike.firstTwoFixed
#print axioms TreeThree.AfterSpike.firstTwoFixed
#check TreeThree.AfterSpike.ninthSize
#print axioms TreeThree.AfterSpike.ninthSize
#check TreeThree.AfterSpike.four
#print axioms TreeThree.AfterSpike.four
#check TreeThree.AfterSpike.encoders
#print axioms TreeThree.AfterSpike.encoders
#check TreeThree.AfterSpike.forced
#print axioms TreeThree.AfterSpike.forced
#print axioms TreeThree.AfterSpike.nonempty
#check TreeThree.AfterSpike.firstTwo
#print axioms TreeThree.AfterSpike.firstTwo
#print axioms TreeThree.AfterSpike.after
#check TreeThree.AfterSpike.length
#print axioms TreeThree.AfterSpike.length
#print axioms TreeThree.AfterSpike.batchLen
#print axioms TreeThree.AfterSpike.batchMem
#print axioms TreeThree.AfterSpike.batchPlay
#check TreeThree.AfterSpike.fourfold
#print axioms TreeThree.AfterSpike.fourfold
#print axioms TreeThree.AfterSpike.render
#print axioms TreeThree.AfterSpike.Render.valid
#print axioms TreeThree.AfterSpike.Render.fee
#print axioms TreeThree.AfterSpike.Render.legal
#print axioms TreeThree.AfterSpike.Render.exclude
#print axioms TreeThree.AfterSpikeLift.liftFull
#print axioms TreeThree.AfterSpikeLift.lift
#print axioms TreeThree.AfterSpikeLift.packetSize
#print axioms TreeThree.AfterSpikeLift.codeSize
#print axioms TreeThree.AfterSpikeLift.matchesAtRoot
#print axioms TreeThree.AfterSpikeLift.codeSafe
#print axioms TreeThree.AfterSpikeLift.codeOmit
#print axioms TreeThree.AfterSpikeLift.codeDepth
#print axioms TreeThree.AfterSpikeLift.codeCeiling
#print axioms TreeThree.AfterSpike.partnerSize
#print axioms TreeThree.AfterSpike.singleArm
#print axioms TreeThree.AfterSpike.fourVertex
#print axioms TreeThree.AfterSpike.partners
#check TreeThree.AfterSpike.eight
#print axioms TreeThree.AfterSpike.eight
#print axioms TreeThree.AfterSpike.partnerValid
#print axioms TreeThree.AfterSpike.partnerDistinct
#print axioms TreeThree.AfterSpike.partnerLegal
#print axioms TreeThree.AfterSpike.partnerRowDistinct
#check TreeThree.AfterSpike.uniquePartner
#print axioms TreeThree.AfterSpike.uniquePartner
#print axioms TreeThree.AfterSpike.payload
#print axioms TreeThree.AfterSpike.remaining
#check TreeThree.AfterSpike.classify
#print axioms TreeThree.AfterSpike.classify
#print axioms TreeThree.AfterSpike.replay
#print axioms TreeThree.AfterSpike.replacement
#print axioms TreeThree.AfterSpike.cannot
#print axioms TreeThree.AfterSpike.shortCases
#print axioms TreeThree.AfterSpike.sideStrip
#print axioms TreeThree.AfterSpike.sideLength
#print axioms TreeThree.AfterSpike.sideCode
#print axioms TreeThree.AfterSpike.sideCase
#print axioms TreeThree.AfterSpike.supplyLong
#print axioms TreeThree.AfterSpike.supply
#print axioms TreeThree.AfterSpikeCode.Input.sub
#print axioms TreeThree.AfterSpikeCode.compile
#print axioms TreeThree.AfterSpikeCode.compileOmitting
#print axioms TreeThree.AfterSpike.strictPayload
#print axioms TreeThree.AfterSpike.warmVariables
#print axioms TreeThree.AfterSpike.WarmRow.exclude
#print axioms TreeThree.AfterSpike.WarmArm.dive
#print axioms TreeThree.AfterSpike.WarmArm.notPack
#print axioms TreeThree.AfterSpike.warmLong
#check TreeThree.AfterSpike.warmSupply
#print axioms TreeThree.AfterSpike.warmSupply
#print axioms TreeThree.FanCut.arity
#print axioms TreeThree.FanCut.bigD
#print axioms TreeThree.FanCut.Domain.down
#print axioms TreeThree.FanCut.State.hn
#print axioms TreeThree.FanCut.State.ha
#print axioms TreeThree.FanCut.State.an
#print axioms TreeThree.FanCut.State.nd
#print axioms TreeThree.FanCut.State.ad
#print axioms TreeThree.FanCut.State.ab
#print axioms TreeThree.FanCut.State.bc
#print axioms TreeThree.FanCut.State.ba
#print axioms TreeThree.FanCut.State.cb
#print axioms TreeThree.FanCut.State.zc
#print axioms TreeThree.FanCut.State.lb
#print axioms TreeThree.FanCut.State.lc
#print axioms TreeThree.FanCut.State.lz
#print axioms TreeThree.FanCut.State.wb
#print axioms TreeThree.FanCut.State.wc
#print axioms TreeThree.FanCut.tagHas
#print axioms TreeThree.FanCut.tagFee
#print axioms TreeThree.FanCut.tagPayload
#print axioms TreeThree.FanCut.tagReflect
#print axioms TreeThree.FanCut.tagAvoid
#print axioms TreeThree.FanCut.prepReflect
#print axioms TreeThree.FanCut.Low.join
#print axioms TreeThree.FanCut.Low.pair
#print axioms TreeThree.FanCut.Low.stem
#print axioms TreeThree.FanCut.Low.small
#print axioms TreeThree.FanCut.tagLow
#print axioms TreeThree.FanCut.prepLow
#print axioms TreeThree.FanCut.familyAbove
#print axioms TreeThree.FanCut.familyInside
#print axioms TreeThree.FanCut.familyBeside
#print axioms TreeThree.FanCut.domAbove
#print axioms TreeThree.FanCut.domInside
#print axioms TreeThree.FanCut.domBeside
#print axioms TreeThree.FanCut.testPast
#print axioms TreeThree.FanCut.testLeaf
#print axioms TreeThree.FanCut.dLevel
#print axioms TreeThree.FanCut.testRootLevel
#print axioms TreeThree.FanCut.testRootReflect
#print axioms TreeThree.FanCut.testCrownSize
#print axioms TreeThree.FanCut.patternCost
#print axioms TreeThree.FanCut.patternReflect
#print axioms TreeThree.FanCut.underPattern
#print axioms TreeThree.FanCut.State.place
#print axioms TreeThree.FanCut.State.label
#print axioms TreeThree.FanCut.State.build
#print axioms TreeThree.FanCut.State.write
#print axioms TreeThree.FanCut.Labels.miss
#print axioms TreeThree.FanCut.Labels.rank
#print axioms TreeThree.FanCut.Labels.low
#print axioms TreeThree.FanCut.Labels.cost
#print axioms TreeThree.FanCut.Labels.read
#print axioms TreeThree.FanCut.Written.info
#print axioms TreeThree.ShiftTax.markerSize
#print axioms TreeThree.ShiftTax.limited
#print axioms TreeThree.ShiftTax.nodeFree
#print axioms TreeThree.ShiftTax.spikeFree
#print axioms TreeThree.ShiftTax.gateFree
#print axioms TreeThree.ShiftTax.stopFree
#print axioms TreeThree.ShiftTax.guarded
#print axioms TreeThree.ShiftTax.move
#print axioms TreeThree.ShiftTax.outer
#print axioms TreeThree.ShiftTax.store
#print axioms TreeThree.ShiftTax.first
#print axioms TreeThree.ShiftTax.restrict
#print axioms TreeThree.ShiftTax.promote
#print axioms TreeThree.ShiftTax.realize
#print axioms TreeThree.ShiftTax.plainLow
#print axioms TreeThree.ShiftTax.singleWrap
#print axioms TreeThree.ShiftTax.liftSingle
#print axioms TreeThree.ShiftTax.singleton
#print axioms TreeThree.ShiftTax.supply
#print axioms TreeThree.ShiftTax.inner
#print axioms TreeThree.ShiftTax.formula
#print axioms TreeThree.ShiftTax.funds
#print axioms TreeThree.ShiftTax.sidePayment
#print axioms TreeThree.ShiftTax.replay
#print axioms TreeThree.ShiftTax.outerValid
#print axioms TreeThree.ShiftTax.global
#print axioms TreeThree.ShiftTax.frontWrap
#print axioms TreeThree.ShiftTax.frontSeed
#print axioms TreeThree.ShiftTax.frontStep
#print axioms TreeThree.ShiftTax.frontRepeat
#print axioms TreeThree.ShiftTax.billMany
#print axioms TreeThree.ShiftTax.billMono
#print axioms TreeThree.ShiftTax.billGain
#print axioms TreeThree.ShiftTax.frontLength
#check TreeThree.ShiftTax.concatenate
#print axioms TreeThree.ShiftTax.concatenate
#print axioms TreeThree.ShiftTax.headroom
#check TreeThree.ShiftTax.capacity
#print axioms TreeThree.ShiftTax.capacity
#print axioms TreeThree.ShiftTax.constraint
#print axioms TreeThree.ShiftTax.affordable
#print axioms TreeThree.ShiftTax.inverse
#print axioms TreeThree.ShiftTax.rounded
#print axioms TreeThree.ShiftTax.sharp
#check TreeThree.ShiftTax.upper
#print axioms TreeThree.ShiftTax.upper
#check TreeThree.ShiftTax.paid
#print axioms TreeThree.ShiftTax.paid
#print axioms TreeThree.ShiftTax.exactGrid
#print axioms TreeThree.ShiftTax.grows
#check TreeThree.ShiftTax.strict
#print axioms TreeThree.ShiftTax.strict
#check TreeThree.ShiftTax.arithmetic
#print axioms TreeThree.ShiftTax.arithmetic
#print axioms TreeThree.ShiftTax.arithmeticPaid
