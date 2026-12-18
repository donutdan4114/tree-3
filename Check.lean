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
