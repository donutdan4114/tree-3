import TreeThree.OpeningSixCap
import TreeThree.SecondThird
import TreeThree.GuardWidth
import TreeThree.PrefixWidth
import TreeThree.GraftWidth
import TreeThree.VectorWidth
import TreeThree.NestWidth
import TreeThree.BinaryDelay
import TreeThree.FourthFan
import TreeThree.OneArm
import TreeThree.StarFinal
import TreeThree.StarListFinal
import TreeThree.MixedList
import TreeThree.SevenKit
import TreeThree.StarObstruction
import TreeThree.SixList
import TreeThree.WordEscape
import TreeThree.SixTests
import TreeThree.SlotMinimum
import TreeThree.TwoRows
import TreeThree.JointBridge
import TreeThree.DoubleStarLayer
import TreeThree.DoubleStarBridge
import TreeThree.MarkedLength
import TreeThree.MiddleLength
import TreeThree.OneSpare
import TreeThree.PairStartSharp
import TreeThree.OneCoverTwo
import TreeThree.UpperStepsBridge
import TreeThree.SideStepsBridge
import TreeThree.SingleSideBridge
import TreeThree.StrictSeedsProbe
import TreeThree.InsideBridge
import TreeThree.InsideNext
import TreeThree.InsideFiveBridge
import TreeThree.FanRows
import TreeThree.AfterSpikeRemaining
import TreeThree.AfterSpikeBridge
import TreeThree.DelayBridge
import TreeThree.SectorLength
import TreeThree.SectorBridge
import TreeThree.TerminalLength
import TreeThree.TerminalBridge
import TreeThree.TaxLeapFinal
import TreeThree.ShiftTax
import TreeThree.TagPeakFirst
import TreeThree.TagExactFinal
import TreeThree.ExtraWidth
import TreeThree.ScoreRun
import TreeThree.TaxNext
import TreeThree.TrioNextAdaptive
import TreeThree.TrioMoreNatural
import TreeThree.PhaseBudget
import TreeThree.DoubleTax
import TreeThree.TrioInterval
import TreeThree.Repeated
import TreeThree.PureFinal
import TreeThree.HyperSpread
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean
#check TreeThree.Second.sameLive
#print axioms TreeThree.Second.sameLive
#check TreeThree.SecondLift.above
#print axioms TreeThree.SecondLift.above
#check TreeThree.SecondMin.twoReady
#print axioms TreeThree.SecondMin.twoReady
#check TreeThree.SecondMin.opening
#print axioms TreeThree.SecondMin.opening
#check TreeThree.Second.actual
#print axioms TreeThree.Second.actual
#check TreeThree.SecondProbe.actual
#print axioms TreeThree.SecondProbe.actual
#check TreeThree.OpeningSix.sharp
#print axioms TreeThree.OpeningSix.sharp
#check TreeThree.OpeningSix.ceilingActual
#print axioms TreeThree.OpeningSix.ceilingActual
#check TreeThree.SecondCap.optimalPair
#print axioms TreeThree.SecondCap.optimalPair
#check TreeThree.SecondCap.three
#print axioms TreeThree.SecondCap.three
#check TreeThree.Second.threeCosts
#print axioms TreeThree.Second.threeCosts
#check TreeThree.Second.thirdActual
#print axioms TreeThree.Second.thirdActual
#check TreeThree.Second.selectedThird
#print axioms TreeThree.Second.selectedThird
#check TreeThree.GuardPair.allRows
#print axioms TreeThree.GuardPair.allRows
#check TreeThree.GuardPrefix.prepend
#print axioms TreeThree.GuardPrefix.prepend
#check TreeThree.GuardPrefix.actual
#print axioms TreeThree.GuardPrefix.actual
#check TreeThree.PrefixWidth.surplus
#print axioms TreeThree.PrefixWidth.surplus
#check TreeThree.PrefixWidth.scoreGap
#print axioms TreeThree.PrefixWidth.scoreGap
#check TreeThree.GraftRows.bound
#print axioms TreeThree.GraftRows.bound
#check TreeThree.GraftRows.actual
#print axioms TreeThree.GraftRows.actual
#check TreeThree.GraftWidth.surplus
#print axioms TreeThree.GraftWidth.surplus
#check TreeThree.GraftWidth.reserve
#print axioms TreeThree.GraftWidth.reserve
#check TreeThree.GraftWidth.capacity
#print axioms TreeThree.GraftWidth.capacity
#check TreeThree.ArmReplay.replay
#print axioms TreeThree.ArmReplay.replay
#check TreeThree.BinaryDelay.delay
#print axioms TreeThree.BinaryDelay.delay
#check TreeThree.BinaryDelay.forced
#print axioms TreeThree.BinaryDelay.forced
#check TreeThree.BinaryDelay.actual
#print axioms TreeThree.BinaryDelay.actual
#check TreeThree.BinaryDelay.nextThree
#print axioms TreeThree.BinaryDelay.nextThree
#check TreeThree.BinaryDelay.atStart
#print axioms TreeThree.BinaryDelay.atStart
#check TreeThree.FourthFan.fan
#print axioms TreeThree.FourthFan.fan
#check TreeThree.FourthFan.Fan.avoidTwo
#print axioms TreeThree.FourthFan.Fan.avoidTwo
#check TreeThree.VectorRun.vector
#print axioms TreeThree.VectorRun.vector
#check TreeThree.VectorPlay.bound
#print axioms TreeThree.VectorPlay.bound
#check TreeThree.VectorPlay.actual
#print axioms TreeThree.VectorPlay.actual
#check TreeThree.VectorWidth.surplus
#print axioms TreeThree.VectorWidth.surplus
#check TreeThree.VectorWidth.reserve
#print axioms TreeThree.VectorWidth.reserve
#check TreeThree.VectorWidth.capacity
#print axioms TreeThree.VectorWidth.capacity
#check TreeThree.NestLetters.alphabet
#print axioms TreeThree.NestLetters.alphabet
#check TreeThree.NestGrowth.covers
#print axioms TreeThree.NestGrowth.covers
#check TreeThree.NestRun.stages
#print axioms TreeThree.NestRun.stages
#check TreeThree.NestRun.launch
#print axioms TreeThree.NestRun.launch
#check TreeThree.NestRun.bound
#print axioms TreeThree.NestRun.bound
#check TreeThree.NestRun.actual
#print axioms TreeThree.NestRun.actual
#check TreeThree.NestWidth.firstPhase
#print axioms TreeThree.NestWidth.firstPhase
#check TreeThree.NestWidth.surplus
#print axioms TreeThree.NestWidth.surplus
#check TreeThree.NestWidth.reserve
#print axioms TreeThree.NestWidth.reserve
#check TreeThree.NestWidth.capacity
#print axioms TreeThree.NestWidth.capacity
#check TreeThree.MixCode.longer
#print axioms TreeThree.MixCode.longer
#check TreeThree.OneArm.forced
#print axioms TreeThree.OneArm.forced
#check TreeThree.OneArm.actual
#print axioms TreeThree.OneArm.actual
#check TreeThree.FullCode.compileStrict
#print axioms TreeThree.FullCode.compileStrict
#check TreeThree.StarWarm.actual
#print axioms TreeThree.StarWarm.actual
#check TreeThree.StarHigh.high
#print axioms TreeThree.StarHigh.high
#check TreeThree.StarHigh.forced
#print axioms TreeThree.StarHigh.forced
#check TreeThree.StarSpare.split
#print axioms TreeThree.StarSpare.split
#check TreeThree.StarTypes.actual
#print axioms TreeThree.StarTypes.actual
#check TreeThree.StarChoice.choose
#print axioms TreeThree.StarChoice.choose
#check TreeThree.StarOpening.first
#print axioms TreeThree.StarOpening.first
#check TreeThree.StarOpening.next
#print axioms TreeThree.StarOpening.next
#check TreeThree.StarOpening.six
#print axioms TreeThree.StarOpening.six
#check TreeThree.StarOpening.actual
#print axioms TreeThree.StarOpening.actual
#check TreeThree.StarBridge.actual
#print axioms TreeThree.StarBridge.actual
#check TreeThree.StarOpening.uppercase
#print axioms TreeThree.StarOpening.uppercase
#check TreeThree.StarDelay.early
#print axioms TreeThree.StarDelay.early
#check TreeThree.StarDelay.forced
#print axioms TreeThree.StarDelay.forced
#check TreeThree.StarDelay.target
#print axioms TreeThree.StarDelay.target
#check TreeThree.StarDelay.two
#print axioms TreeThree.StarDelay.two
#check TreeThree.MiddleDelay.early
#print axioms TreeThree.MiddleDelay.early
#check TreeThree.MiddleDelay.forced
#print axioms TreeThree.MiddleDelay.forced
#check TreeThree.StarSizes.second
#print axioms TreeThree.StarSizes.second
#check TreeThree.StarList.thirteen
#print axioms TreeThree.StarList.thirteen
#check TreeThree.StarList.second
#print axioms TreeThree.StarList.second
#check TreeThree.StarList.uppercase
#print axioms TreeThree.StarList.uppercase
#check TreeThree.MixedDelay.early
#print axioms TreeThree.MixedDelay.early
#check TreeThree.MixedDelay.forced
#print axioms TreeThree.MixedDelay.forced
#check TreeThree.MixedList.eleven
#print axioms TreeThree.MixedList.eleven
#check TreeThree.MixedList.second
#print axioms TreeThree.MixedList.second
#check TreeThree.MixedList.uppercase
#print axioms TreeThree.MixedList.uppercase
#check TreeThree.PrefixReplay.Code.early
#print axioms TreeThree.PrefixReplay.Code.early
#check TreeThree.PrefixReplay.Delayed.forced
#print axioms TreeThree.PrefixReplay.Delayed.forced
#check TreeThree.SevenKit.path
#print axioms TreeThree.SevenKit.path
#check TreeThree.SevenKit.spine
#print axioms TreeThree.SevenKit.spine
#check TreeThree.SevenKit.Kit.compare
#print axioms TreeThree.SevenKit.Kit.compare
#check TreeThree.StarObstruction.obstruction
#print axioms TreeThree.StarObstruction.obstruction
#check TreeThree.SevenTarget.code
#print axioms TreeThree.SevenTarget.code
#check TreeThree.SevenWarm.path
#print axioms TreeThree.SevenWarm.path
#check TreeThree.SevenWarm.spine
#print axioms TreeThree.SevenWarm.spine
#check TreeThree.SevenList.delay
#print axioms TreeThree.SevenList.delay
#check TreeThree.SevenList.forced
#print axioms TreeThree.SevenList.forced
#check TreeThree.SevenList.seven
#print axioms TreeThree.SevenList.seven
#check TreeThree.SevenList.second
#print axioms TreeThree.SevenList.second
#check TreeThree.SevenList.uppercase
#print axioms TreeThree.SevenList.uppercase
#check TreeThree.UnaryCube.code
#print axioms TreeThree.UnaryCube.code
#check TreeThree.UnaryWarm.actual
#print axioms TreeThree.UnaryWarm.actual
#check TreeThree.SixList.delayed
#print axioms TreeThree.SixList.delayed
#check TreeThree.SixList.forced
#print axioms TreeThree.SixList.forced
#check TreeThree.SixList.six
#print axioms TreeThree.SixList.six
#check TreeThree.SixList.second
#print axioms TreeThree.SixList.second
#check TreeThree.SixList.uppercase
#print axioms TreeThree.SixList.uppercase
#check TreeThree.WordObstruction.obstruction
#print axioms TreeThree.WordObstruction.obstruction
#check TreeThree.WordObstruction.escape
#print axioms TreeThree.WordObstruction.escape
#check TreeThree.SixTests.compare
#print axioms TreeThree.SixTests.compare
#check TreeThree.SixTests.lookup
#print axioms TreeThree.SixTests.lookup
#check TreeThree.SixTests.ready
#print axioms TreeThree.SixTests.ready
#check TreeThree.SixTests.response
#print axioms TreeThree.SixTests.response
#check TreeThree.SixTests.determine
#print axioms TreeThree.SixTests.determine
#check TreeThree.SixTests.recover
#print axioms TreeThree.SixTests.recover
#check TreeThree.SixTests.same
#print axioms TreeThree.SixTests.same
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
#check TreeThree.ExtraWarm.actual
#print axioms TreeThree.ExtraWarm.actual
#check TreeThree.Extra.splitMiss
#print axioms TreeThree.Extra.splitMiss
#check TreeThree.Extra.Pair.back
#print axioms TreeThree.Extra.Pair.back
#check TreeThree.Extra.Image.reflect
#print axioms TreeThree.Extra.Image.reflect
#check TreeThree.Extra.Image.price
#print axioms TreeThree.Extra.Image.price
#check TreeThree.Extra.code
#print axioms TreeThree.Extra.code
#check TreeThree.Extra.delayed
#print axioms TreeThree.Extra.delayed
#check TreeThree.Extra.forced
#print axioms TreeThree.Extra.forced
#check TreeThree.Extra.question
#print axioms TreeThree.Extra.question
#check TreeThree.Extra.two
#print axioms TreeThree.Extra.two
#check TreeThree.TwoRows.arms
#print axioms TreeThree.TwoRows.arms
#check TreeThree.TwoRows.larger
#print axioms TreeThree.TwoRows.larger
#check TreeThree.TwoRows.second
#print axioms TreeThree.TwoRows.second
#check TreeThree.TwoRows.answers
#print axioms TreeThree.TwoRows.answers
#check TreeThree.TwoRows.uppercase
#print axioms TreeThree.TwoRows.uppercase
#check TreeThree.JointWarm.actual
#print axioms TreeThree.JointWarm.actual
#check TreeThree.JointQuiet.choose
#print axioms TreeThree.JointQuiet.choose
#check TreeThree.JointQuiet.Image.reflect
#print axioms TreeThree.JointQuiet.Image.reflect
#check TreeThree.JointQuiet.code
#print axioms TreeThree.JointQuiet.code
#check TreeThree.UpperPack.make
#print axioms TreeThree.UpperPack.make
#check TreeThree.JointPack.Kit.reflect
#print axioms TreeThree.JointPack.Kit.reflect
#check TreeThree.JointPack.Kit.separate
#print axioms TreeThree.JointPack.Kit.separate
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
#check TreeThree.JointForce.marked
#print axioms TreeThree.JointForce.marked
#check TreeThree.JointForce.out
#print axioms TreeThree.JointForce.out
#check TreeThree.JointForce.second
#print axioms TreeThree.JointForce.second
#check TreeThree.JointForce.answers
#print axioms TreeThree.JointForce.answers
#check TreeThree.ThirdShape.pick
#print axioms TreeThree.ThirdShape.pick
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
#check TreeThree.FiveRows.play
#print axioms TreeThree.FiveRows.play
#check TreeThree.ChoiceArm.reflect
#print axioms TreeThree.ChoiceArm.reflect
#check TreeThree.ChoiceArm.separate
#print axioms TreeThree.ChoiceArm.separate
#check TreeThree.UpperStar.star
#print axioms TreeThree.UpperStar.star
#check TreeThree.DoubleStar.twice
#print axioms TreeThree.DoubleStar.twice
#check TreeThree.DoubleStar.Star.double
#print axioms TreeThree.DoubleStar.Star.double
#check TreeThree.DoubleStar.Image.reflect
#print axioms TreeThree.DoubleStar.Image.reflect
#check TreeThree.DoubleStar.Image.price
#print axioms TreeThree.DoubleStar.Image.price
#check TreeThree.DoubleStar.Image.safe
#print axioms TreeThree.DoubleStar.Image.safe
#check TreeThree.DoubleStar.chooseStar
#print axioms TreeThree.DoubleStar.chooseStar
#check TreeThree.DoubleStar.replace
#print axioms TreeThree.DoubleStar.replace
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
#check TreeThree.MarkedPay.big
#print axioms TreeThree.MarkedPay.big
#check TreeThree.MarkedTrim.chain
#print axioms TreeThree.MarkedTrim.chain
#check TreeThree.MarkedTrim.reserve
#print axioms TreeThree.MarkedTrim.reserve
#check TreeThree.MarkedCut.expand
#print axioms TreeThree.MarkedCut.expand
#check TreeThree.MarkedCut.filler
#print axioms TreeThree.MarkedCut.filler
#check TreeThree.MarkedCut.low
#print axioms TreeThree.MarkedCut.low
#check TreeThree.MarkedCut.price
#print axioms TreeThree.MarkedCut.price
#check TreeThree.MarkedCut.avoid
#print axioms TreeThree.MarkedCut.avoid
#check TreeThree.MarkedCut.replay
#print axioms TreeThree.MarkedCut.replay
#check TreeThree.MarkedCut.affordable
#print axioms TreeThree.MarkedCut.affordable
#check TreeThree.MarkedCut.atCut
#print axioms TreeThree.MarkedCut.atCut
#check TreeThree.MarkedCut.split
#print axioms TreeThree.MarkedCut.split
#check TreeThree.MarkedCut.Product.least
#print axioms TreeThree.MarkedCut.Product.least
#check TreeThree.MarkedCut.product
#print axioms TreeThree.MarkedCut.product
#check TreeThree.MarkedCut.order
#print axioms TreeThree.MarkedCut.order
#check TreeThree.MarkedCut.last
#print axioms TreeThree.MarkedCut.last
#check TreeThree.MarkedCut.stages
#print axioms TreeThree.MarkedCut.stages
#check TreeThree.MarkedCut.length
#print axioms TreeThree.MarkedCut.length
#check TreeThree.MiddleCut.expand
#print axioms TreeThree.MiddleCut.expand
#check TreeThree.MiddleCut.reserve
#print axioms TreeThree.MiddleCut.reserve
#check TreeThree.MiddleCut.warm
#print axioms TreeThree.MiddleCut.warm
#check TreeThree.MiddlePacket.Hback
#print axioms TreeThree.MiddlePacket.Hback
#check TreeThree.MiddlePacket.Kback
#print axioms TreeThree.MiddlePacket.Kback
#check TreeThree.MiddlePacket.Image.make
#print axioms TreeThree.MiddlePacket.Image.make
#check TreeThree.MiddlePacket.Image.price
#print axioms TreeThree.MiddlePacket.Image.price
#check TreeThree.MiddlePacket.Image.separate
#print axioms TreeThree.MiddlePacket.Image.separate
#check TreeThree.MiddlePacket.Image.reflect
#print axioms TreeThree.MiddlePacket.Image.reflect
#check TreeThree.MiddleCut.replay
#print axioms TreeThree.MiddleCut.replay
#check TreeThree.MiddleCut.fillerOrder
#print axioms TreeThree.MiddleCut.fillerOrder
#check TreeThree.MiddleCut.payRows
#print axioms TreeThree.MiddleCut.payRows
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
#check TreeThree.MiddleCut.least
#print axioms TreeThree.MiddleCut.least
#check TreeThree.MiddleCut.last
#print axioms TreeThree.MiddleCut.last
#check TreeThree.MiddleCut.forcedAt
#print axioms TreeThree.MiddleCut.forcedAt
#check TreeThree.MiddleCut.forced
#print axioms TreeThree.MiddleCut.forced
#check TreeThree.MiddleSingle.reserve
#print axioms TreeThree.MiddleSingle.reserve
#check TreeThree.MiddleSingle.replay
#print axioms TreeThree.MiddleSingle.replay
#check TreeThree.MiddleSingle.affordable
#print axioms TreeThree.MiddleSingle.affordable
#check TreeThree.MiddleSingle.split
#print axioms TreeThree.MiddleSingle.split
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
#check TreeThree.MiddleCut.parts
#print axioms TreeThree.MiddleCut.parts
#check TreeThree.MiddleCut.endpoint
#print axioms TreeThree.MiddleCut.endpoint
#check TreeThree.MiddleCut.factor
#print axioms TreeThree.MiddleCut.factor
#check TreeThree.MiddleCut.length
#print axioms TreeThree.MiddleCut.length
#check TreeThree.OneSpare.twoBack
#print axioms TreeThree.OneSpare.twoBack
#check TreeThree.OneSpare.noUnary
#print axioms TreeThree.OneSpare.noUnary
#check TreeThree.OneSpare.noTwo
#print axioms TreeThree.OneSpare.noTwo
#check TreeThree.OneSpare.prefixPlay
#print axioms TreeThree.OneSpare.prefixPlay
#check TreeThree.OneSpare.supply
#print axioms TreeThree.OneSpare.supply
#check TreeThree.OneSpare.actual
#print axioms TreeThree.OneSpare.actual
#check TreeThree.PairStart.first
#print axioms TreeThree.PairStart.first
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
#check TreeThree.PairStart.runPrefix
#print axioms TreeThree.PairStart.runPrefix
#check TreeThree.LeastUpper.replay
#print axioms TreeThree.LeastUpper.replay
#check TreeThree.LeastUpper.warm
#print axioms TreeThree.LeastUpper.warm
#check TreeThree.LeastUpper.split
#print axioms TreeThree.LeastUpper.split
#check TreeThree.LeastUpper.fixedMaximum
#print axioms TreeThree.LeastUpper.fixedMaximum
#check TreeThree.LeastUpper.length
#print axioms TreeThree.LeastUpper.length
#check TreeThree.OneCover.replay
#print axioms TreeThree.OneCover.replay
#check TreeThree.OneCover.exclude
#print axioms TreeThree.OneCover.exclude
#check TreeThree.OneCover.opening
#print axioms TreeThree.OneCover.opening
#check TreeThree.OneCover.reduce
#print axioms TreeThree.OneCover.reduce
#check TreeThree.OneCover.row
#print axioms TreeThree.OneCover.row
#check TreeThree.OneCover.length
#print axioms TreeThree.OneCover.length
#check TreeThree.OneCover.twoRows
#print axioms TreeThree.OneCover.twoRows
#check TreeThree.OneCover.twoLength
#print axioms TreeThree.OneCover.twoLength
#check TreeThree.UpperSteps.actual
#print axioms TreeThree.UpperSteps.actual
#check TreeThree.UpperSteps.choices
#print axioms TreeThree.UpperSteps.choices
#check TreeThree.UpperSteps.thinOrder
#print axioms TreeThree.UpperSteps.thinOrder
#check TreeThree.UpperSteps.thinOpt
#print axioms TreeThree.UpperSteps.thinOpt
#check TreeThree.UpperSteps.rows
#print axioms TreeThree.UpperSteps.rows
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
#check TreeThree.SideSteps.front
#print axioms TreeThree.SideSteps.front
#check TreeThree.SideSteps.allTips
#print axioms TreeThree.SideSteps.allTips
#check TreeThree.SideSteps.alternatives
#print axioms TreeThree.SideSteps.alternatives
#check TreeThree.SideSteps.bareRow
#print axioms TreeThree.SideSteps.bareRow
#check TreeThree.SideSteps.longer
#print axioms TreeThree.SideSteps.longer
#check TreeThree.SideSteps.first
#print axioms TreeThree.SideSteps.first
#check TreeThree.SideSteps.peel
#print axioms TreeThree.SideSteps.peel
#check TreeThree.SideSteps.stages
#print axioms TreeThree.SideSteps.stages
#check TreeThree.SideSteps.fifth
#print axioms TreeThree.SideSteps.fifth
#check TreeThree.SideSteps.length
#print axioms TreeThree.SideSteps.length
#check TreeThree.SideSteps.fifthCost
#print axioms TreeThree.SideSteps.fifthCost
#check TreeThree.SideSteps.uppercase
#print axioms TreeThree.SideSteps.uppercase
#check TreeThree.SingleSide.view
#print axioms TreeThree.SingleSide.view
#check TreeThree.SingleSide.form
#print axioms TreeThree.SingleSide.form
#check TreeThree.SingleSide.order
#print axioms TreeThree.SingleSide.order
#check TreeThree.SingleSide.classOf
#print axioms TreeThree.SingleSide.classOf
#check TreeThree.SingleSide.start
#print axioms TreeThree.SingleSide.start
#check TreeThree.SingleSide.split
#print axioms TreeThree.SingleSide.split
#check TreeThree.SingleSide.length
#print axioms TreeThree.SingleSide.length
#check TreeThree.SingleSide.choose
#print axioms TreeThree.SingleSide.choose
#check TreeThree.FivePair.spec
#print axioms TreeThree.FivePair.spec
#check TreeThree.FivePair.stages
#print axioms TreeThree.FivePair.stages
#check TreeThree.FivePair.product
#print axioms TreeThree.FivePair.product
#check TreeThree.FivePair.factor
#print axioms TreeThree.FivePair.factor
#check TreeThree.SingleSide.attain
#print axioms TreeThree.SingleSide.attain
#check TreeThree.SingleSide.sixthSeventh
#print axioms TreeThree.SingleSide.sixthSeventh
#check TreeThree.SingleSide.rows
#print axioms TreeThree.SingleSide.rows
#check TreeThree.SingleSide.uppercase
#print axioms TreeThree.SingleSide.uppercase
#check TreeThree.StrictSeeds.oneOf
#print axioms TreeThree.StrictSeeds.oneOf
#check TreeThree.StrictSeeds.opening
#print axioms TreeThree.StrictSeeds.opening
#check TreeThree.StrictSeeds.unique
#print axioms TreeThree.StrictSeeds.unique
#check TreeThree.StrictSeeds.legal
#print axioms TreeThree.StrictSeeds.legal
#check TreeThree.StrictSeeds.count
#print axioms TreeThree.StrictSeeds.count
#check TreeThree.StrictSeeds.occurs
#print axioms TreeThree.StrictSeeds.occurs
#check TreeThree.StrictSeeds.onlySpike
#print axioms TreeThree.StrictSeeds.onlySpike
#check TreeThree.StrictSeeds.recognize
#print axioms TreeThree.StrictSeeds.recognize
#check TreeThree.InsideTerminal.back
#print axioms TreeThree.InsideTerminal.back
#check TreeThree.InsideGroup.compile
#print axioms TreeThree.InsideGroup.compile
#check TreeThree.InsideRay.compile
#print axioms TreeThree.InsideRay.compile
#check TreeThree.InsideWarm.supply
#print axioms TreeThree.InsideWarm.supply
#check TreeThree.Inside.labelBack
#print axioms TreeThree.Inside.labelBack
#check TreeThree.Inside.choose
#print axioms TreeThree.Inside.choose
#check TreeThree.Inside.Image.bound
#print axioms TreeThree.Inside.Image.bound
#check TreeThree.Inside.Image.back
#print axioms TreeThree.Inside.Image.back
#check TreeThree.Inside.replay
#print axioms TreeThree.Inside.replay
#check TreeThree.Inside.improve
#print axioms TreeThree.Inside.improve
#check TreeThree.Inside.strictFirst
#print axioms TreeThree.Inside.strictFirst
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
#check TreeThree.Inside.three
#print axioms TreeThree.Inside.three
#check TreeThree.Inside.uppercase
#print axioms TreeThree.Inside.uppercase
#check TreeThree.InsideNext.full
#print axioms TreeThree.InsideNext.full
#check TreeThree.InsideNext.price
#print axioms TreeThree.InsideNext.price
#check TreeThree.InsideDepth.enough
#print axioms TreeThree.InsideDepth.enough
#check TreeThree.InsideDepth.continuation
#print axioms TreeThree.InsideDepth.continuation
#check TreeThree.InsideDepth.allFunds
#print axioms TreeThree.InsideDepth.allFunds
#check TreeThree.InsideDepth.Full.cost
#print axioms TreeThree.InsideDepth.Full.cost
#check TreeThree.InsideDepth.Full.middle
#print axioms TreeThree.InsideDepth.Full.middle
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
#check TreeThree.FanCut.code
#print axioms TreeThree.FanCut.code
#check TreeThree.FanCut.bound
#print axioms TreeThree.FanCut.bound
#check TreeThree.FanCut.pay
#print axioms TreeThree.FanCut.pay
#check TreeThree.FanCut.exactSingle
#print axioms TreeThree.FanCut.exactSingle
#check TreeThree.FanCut.exactPair
#print axioms TreeThree.FanCut.exactPair
#check TreeThree.FanCut.exactRest
#print axioms TreeThree.FanCut.exactRest
#check TreeThree.FanCut.forced
#print axioms TreeThree.FanCut.forced
#check TreeThree.FanCut.mandatory
#print axioms TreeThree.FanCut.mandatory
#check TreeThree.FanCut.fixedRow
#print axioms TreeThree.FanCut.fixedRow
#check TreeThree.FanCut.pairRow
#print axioms TreeThree.FanCut.pairRow
#check TreeThree.FanCut.five
#print axioms TreeThree.FanCut.five
#check TreeThree.FanCut.uppercase
#print axioms TreeThree.FanCut.uppercase
#check TreeThree.AfterSpike.common
#print axioms TreeThree.AfterSpike.common
#check TreeThree.AfterSpike.eight
#print axioms TreeThree.AfterSpike.eight
#check TreeThree.AfterSpike.uniquePartner
#print axioms TreeThree.AfterSpike.uniquePartner
#check TreeThree.AfterSpike.warmSupply
#print axioms TreeThree.AfterSpike.warmSupply
#check TreeThree.AfterSpike.Render.back
#print axioms TreeThree.AfterSpike.Render.back
#check TreeThree.AfterSpike.fourfold
#print axioms TreeThree.AfterSpike.fourfold
#check TreeThree.AfterSpike.defeat
#print axioms TreeThree.AfterSpike.defeat
#check TreeThree.AfterSpike.encoders
#print axioms TreeThree.AfterSpike.encoders
#check TreeThree.AfterSpike.forced
#print axioms TreeThree.AfterSpike.forced
#check TreeThree.AfterSpike.firstTwo
#print axioms TreeThree.AfterSpike.firstTwo
#check TreeThree.AfterSpike.length
#print axioms TreeThree.AfterSpike.length
#check TreeThree.AfterSpike.classify
#print axioms TreeThree.AfterSpike.classify
#check TreeThree.AfterSpike.firstTwoFixed
#print axioms TreeThree.AfterSpike.firstTwoFixed
#check TreeThree.AfterSpike.ninthSize
#print axioms TreeThree.AfterSpike.ninthSize
#check TreeThree.AfterSpike.four
#print axioms TreeThree.AfterSpike.four
#check TreeThree.AfterSpike.allNine
#print axioms TreeThree.AfterSpike.allNine
#check TreeThree.AfterSpike.uppercase
#print axioms TreeThree.AfterSpike.uppercase
#check TreeThree.AfterSpike.openSlot
#print axioms TreeThree.AfterSpike.openSlot
#check TreeThree.AfterSpike.highSupply
#print axioms TreeThree.AfterSpike.highSupply
#check TreeThree.AfterSpike.trim
#print axioms TreeThree.AfterSpike.trim
#check TreeThree.AfterSpike.fillers
#print axioms TreeThree.AfterSpike.fillers
#check TreeThree.AfterSpike.moveHigh
#print axioms TreeThree.AfterSpike.moveHigh
#check TreeThree.AfterSpike.Gate.wait
#print axioms TreeThree.AfterSpike.Gate.wait
#check TreeThree.AfterSpike.Gate.affordable
#print axioms TreeThree.AfterSpike.Gate.affordable
#check TreeThree.AfterSpike.firstReach
#print axioms TreeThree.AfterSpike.firstReach
#check TreeThree.AfterSpike.cutAt
#print axioms TreeThree.AfterSpike.cutAt
#check TreeThree.AfterSpike.longDelay
#print axioms TreeThree.AfterSpike.longDelay
#check TreeThree.AfterSpike.delayStart
#print axioms TreeThree.AfterSpike.delayStart
#check TreeThree.AfterSpike.delayLength
#print axioms TreeThree.AfterSpike.delayLength
#check TreeThree.AfterSpike.firstFour
#print axioms TreeThree.AfterSpike.firstFour
#check TreeThree.AfterSpike.firstFourFixed
#print axioms TreeThree.AfterSpike.firstFourFixed
#check TreeThree.AfterSpike.threeEleven
#print axioms TreeThree.AfterSpike.threeEleven
#check TreeThree.AfterSpike.allEleven
#print axioms TreeThree.AfterSpike.allEleven
#check TreeThree.AfterSpike.uppercaseNext
#print axioms TreeThree.AfterSpike.uppercaseNext
#check TreeThree.AfterSpike.guardFillers
#print axioms TreeThree.AfterSpike.guardFillers
#check TreeThree.AfterSpike.sectorLimit
#print axioms TreeThree.AfterSpike.sectorLimit
#check TreeThree.AfterSpike.Sector.split
#print axioms TreeThree.AfterSpike.Sector.split
#check TreeThree.AfterSpike.Pivot.cut
#print axioms TreeThree.AfterSpike.Pivot.cut
#check TreeThree.AfterSpike.Sector.phase
#print axioms TreeThree.AfterSpike.Sector.phase
#check TreeThree.AfterSpike.Sector.delay
#print axioms TreeThree.AfterSpike.Sector.delay
#check TreeThree.AfterSpike.sectorExtend
#print axioms TreeThree.AfterSpike.sectorExtend
#check TreeThree.AfterSpike.sectorWide
#print axioms TreeThree.AfterSpike.sectorWide
#check TreeThree.AfterSpike.sevenSupply
#print axioms TreeThree.AfterSpike.sevenSupply
#check TreeThree.AfterSpike.seventh
#print axioms TreeThree.AfterSpike.seventh
#check TreeThree.AfterSpike.fifthAndSixth
#print axioms TreeThree.AfterSpike.fifthAndSixth
#check TreeThree.AfterSpike.whole
#print axioms TreeThree.AfterSpike.whole
#check TreeThree.AfterSpike.sevenStart
#print axioms TreeThree.AfterSpike.sevenStart
#check TreeThree.AfterSpike.restoreScore
#print axioms TreeThree.AfterSpike.restoreScore
#check TreeThree.AfterSpike.sectorLength
#print axioms TreeThree.AfterSpike.sectorLength
#check TreeThree.AfterSpike.threeFourteen
#print axioms TreeThree.AfterSpike.threeFourteen
#check TreeThree.AfterSpike.allFourteen
#print axioms TreeThree.AfterSpike.allFourteen
#check TreeThree.AfterSpike.uppercaseSector
#print axioms TreeThree.AfterSpike.uppercaseSector
#check TreeThree.AfterSpike.terminalCovers
#print axioms TreeThree.AfterSpike.terminalCovers
#check TreeThree.AfterSpike.eighthSupply
#print axioms TreeThree.AfterSpike.eighthSupply
#check TreeThree.AfterSpike.eighthPair
#print axioms TreeThree.AfterSpike.eighthPair
#check TreeThree.AfterSpike.terminalFill
#print axioms TreeThree.AfterSpike.terminalFill
#check TreeThree.AfterSpike.terminalTrim
#print axioms TreeThree.AfterSpike.terminalTrim
#check TreeThree.AfterSpike.LastSlot.move
#print axioms TreeThree.AfterSpike.LastSlot.move
#check TreeThree.AfterSpike.terminalCut
#print axioms TreeThree.AfterSpike.terminalCut
#check TreeThree.AfterSpike.terminalSplit
#print axioms TreeThree.AfterSpike.terminalSplit
#check TreeThree.AfterSpike.terminalRowLength
#print axioms TreeThree.AfterSpike.terminalRowLength
#check TreeThree.AfterSpike.terminalLength
#print axioms TreeThree.AfterSpike.terminalLength
#check TreeThree.AfterSpike.upperTwo
#print axioms TreeThree.AfterSpike.upperTwo
#check TreeThree.AfterSpike.eightStart
#print axioms TreeThree.AfterSpike.eightStart
#check TreeThree.AfterSpike.threeFifteen
#print axioms TreeThree.AfterSpike.threeFifteen
#check TreeThree.AfterSpike.allFifteen
#print axioms TreeThree.AfterSpike.allFifteen
#check TreeThree.AfterSpike.uppercaseTerminal
#print axioms TreeThree.AfterSpike.uppercaseTerminal
#check TreeThree.ShiftTax.concatenate
#print axioms TreeThree.ShiftTax.concatenate
#check TreeThree.ShiftTax.capacity
#print axioms TreeThree.ShiftTax.capacity
#check TreeThree.ShiftTax.upper
#print axioms TreeThree.ShiftTax.upper
#check TreeThree.ShiftTax.paid
#print axioms TreeThree.ShiftTax.paid
#check TreeThree.ShiftTax.strict
#print axioms TreeThree.ShiftTax.strict
#check TreeThree.ShiftTax.arithmetic
#print axioms TreeThree.ShiftTax.arithmetic
#check TreeThree.GuardTriple.actual
#print axioms TreeThree.GuardTriple.actual
#check TreeThree.GuardWidth.capacity
#print axioms TreeThree.GuardWidth.capacity
#check TreeThree.GuardWidth.advancement
#print axioms TreeThree.GuardWidth.advancement
#check TreeThree.GuardWidth.longerClock
#print axioms TreeThree.GuardWidth.longerClock
#check TreeThree.TaxLeap.paid
#print axioms TreeThree.TaxLeap.paid
#check TreeThree.TaxLeap.Diagonal.paid
#print axioms TreeThree.TaxLeap.Diagonal.paid
#check TreeThree.TaxLeap.Diagonal.arithmeticFull
#print axioms TreeThree.TaxLeap.Diagonal.arithmeticFull
#check TreeThree.TaxLeap.Diagonal.full
#print axioms TreeThree.TaxLeap.Diagonal.full
#check TreeThree.TaxLeap.Diagonal.upper
#print axioms TreeThree.TaxLeap.Diagonal.upper
#check TreeThree.TaxLeap.Diagonal.arithmetic
#print axioms TreeThree.TaxLeap.Diagonal.arithmetic
#check TreeThree.Profile.Maxed.above
#print axioms TreeThree.Profile.Maxed.above
#check TreeThree.TagPeak.atClosure
#print axioms TreeThree.TagPeak.atClosure
#check TreeThree.TagPeak.iffNext
#print axioms TreeThree.TagPeak.iffNext
#check TreeThree.TagPeak.probes
#print axioms TreeThree.TagPeak.probes
#check TreeThree.TagPeak.onlyOne
#print axioms TreeThree.TagPeak.onlyOne
#check TreeThree.TagPeak.actual
#print axioms TreeThree.TagPeak.actual
#check TreeThree.RayShape.criterion
#print axioms TreeThree.RayShape.criterion
#check TreeThree.TagExact.localTest
#print axioms TreeThree.TagExact.localTest
#check TreeThree.TagExact.actual
#print axioms TreeThree.TagExact.actual
#check TreeThree.TagExact.pairSolved
#print axioms TreeThree.TagExact.pairSolved
#check TreeThree.TagExact.parity
#print axioms TreeThree.TagExact.parity
#check TreeThree.TrioNext.paidIff
#print axioms TreeThree.TrioNext.paidIff
#check TreeThree.TrioNext.tagged
#print axioms TreeThree.TrioNext.tagged
#check TreeThree.TrioNext.actual
#print axioms TreeThree.TrioNext.actual
#check TreeThree.TrioNext.adaptive
#print axioms TreeThree.TrioNext.adaptive
#check TreeThree.ExtraWidth.comparison
#print axioms TreeThree.ExtraWidth.comparison
#check TreeThree.ScoreRun.rounded
#print axioms TreeThree.ScoreRun.rounded
#check TreeThree.TaxNext.growth
#print axioms TreeThree.TaxNext.growth
#check TreeThree.TaxNext.comparison
#print axioms TreeThree.TaxNext.comparison
#check TreeThree.TaxNext.arithmetic
#print axioms TreeThree.TaxNext.arithmetic
#check TreeThree.TrioMore.length
#print axioms TreeThree.TrioMore.length
#check TreeThree.TrioMore.sizes
#print axioms TreeThree.TrioMore.sizes
#check TreeThree.TrioMore.pairSpec
#print axioms TreeThree.TrioMore.pairSpec
#check TreeThree.TrioMore.tripleSpec
#print axioms TreeThree.TrioMore.tripleSpec
#check TreeThree.PhaseBudget.comparison
#print axioms TreeThree.PhaseBudget.comparison
#check TreeThree.PhaseBudget.fixed
#print axioms TreeThree.PhaseBudget.fixed
#check TreeThree.DoubleTax.comparison
#print axioms TreeThree.DoubleTax.comparison
#check TreeThree.DoubleTax.arithmetic
#print axioms TreeThree.DoubleTax.arithmetic
#check TreeThree.DoubleTax.repeated
#print axioms TreeThree.DoubleTax.repeated
#check TreeThree.Trio.comparison
#print axioms TreeThree.Trio.comparison
#check TreeThree.Trio.arithmetic
#print axioms TreeThree.Trio.arithmetic
#check TreeThree.Trio.sizes
#print axioms TreeThree.Trio.sizes
#check TreeThree.Trio.length
#print axioms TreeThree.Trio.length
#check TreeThree.Repeated.comparison
#print axioms TreeThree.Repeated.comparison
#check TreeThree.Repeated.arithmetic
#print axioms TreeThree.Repeated.arithmetic
#check TreeThree.PureFinal.fixed
#print axioms TreeThree.PureFinal.fixed
#check TreeThree.PureFinal.interval
#print axioms TreeThree.PureFinal.interval
#check TreeThree.HyperBound.comparison
#print axioms TreeThree.HyperBound.comparison
#check TreeThree.HyperCompare.spreadTo
#print axioms TreeThree.HyperCompare.spreadTo
#check TreeThree.DiagonalNext.comparison
#print axioms TreeThree.DiagonalNext.comparison
#check TreeThree.DiagonalNext.growth
#print axioms TreeThree.DiagonalNext.growth
#check TreeThree.DiagonalNext.steps
#print axioms TreeThree.DiagonalNext.steps
#check TreeThree.BoostNext.comparison
#print axioms TreeThree.BoostNext.comparison
#check TreeThree.BoostNext.growth
#print axioms TreeThree.BoostNext.growth
#check TreeThree.BoostNext.steps
#print axioms TreeThree.BoostNext.steps
#check TreeThree.BoostNext.cheap
#print axioms TreeThree.BoostNext.cheap
#check TreeThree.SafeBoost.comparison
#print axioms TreeThree.SafeBoost.comparison
#check TreeThree.SafeBoost.steps
#print axioms TreeThree.SafeBoost.steps
#check TreeThree.SafeBoost.growth
#print axioms TreeThree.SafeBoost.growth
#check TreeThree.SafeBound.comparison
#print axioms TreeThree.SafeBound.comparison
#check TreeThree.SafeBound.growth
#print axioms TreeThree.SafeBound.growth
#check TreeThree.HighFan.comparison
#print axioms TreeThree.HighFan.comparison
#check TreeThree.HighFan.distance
#print axioms TreeThree.HighFan.distance
#check TreeThree.FanGuard.distance
#print axioms TreeThree.FanGuard.distance
#check TreeThree.FanGuard.comparison
#print axioms TreeThree.FanGuard.comparison
#check TreeThree.Guard.distance
#print axioms TreeThree.Guard.distance
#check TreeThree.Guard.comparison
#print axioms TreeThree.Guard.comparison
#check TreeThree.AfterBand.distance
#print axioms TreeThree.AfterBand.distance
#check TreeThree.AfterBand.comparison
#print axioms TreeThree.AfterBand.comparison
#check TreeThree.Segment.comparison
#print axioms TreeThree.Segment.comparison
#check TreeThree.Band.comparison
#print axioms TreeThree.Band.comparison
#check TreeThree.Band.distance
#print axioms TreeThree.Band.distance
#check TreeThree.BandTail.comparison
#print axioms TreeThree.BandTail.comparison
#check TreeThree.BandTail.distance
#print axioms TreeThree.BandTail.distance
#check TreeThree.Spine.factor
#print axioms TreeThree.Spine.factor
#check TreeThree.Spine.gap
#print axioms TreeThree.Spine.gap
#check TreeThree.Spine.comparison
#print axioms TreeThree.Spine.comparison
#check TreeThree.Surplus.comparison
#print axioms TreeThree.Surplus.comparison
#check TreeThree.Goucher.comparison
#print axioms TreeThree.Goucher.comparison

-- Use the same traversal Lean uses to find axioms. Each constant is visited once.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, s) := ((do
    CollectAxioms.collect ``TreeThree.Second.sameLive
    CollectAxioms.collect ``TreeThree.SecondLift.above
    CollectAxioms.collect ``TreeThree.SecondMin.twoReady
    CollectAxioms.collect ``TreeThree.SecondMin.opening
    CollectAxioms.collect ``TreeThree.Second.actual
    CollectAxioms.collect ``TreeThree.SecondProbe.actual
    CollectAxioms.collect ``TreeThree.OpeningSix.sharp
    CollectAxioms.collect ``TreeThree.OpeningSix.ceilingActual
    CollectAxioms.collect ``TreeThree.SecondCap.optimalPair
    CollectAxioms.collect ``TreeThree.SecondCap.three
    CollectAxioms.collect ``TreeThree.Second.threeCosts
    CollectAxioms.collect ``TreeThree.Second.thirdActual
    CollectAxioms.collect ``TreeThree.Second.selectedThird
    CollectAxioms.collect ``TreeThree.GuardPair.allRows
    CollectAxioms.collect ``TreeThree.GuardPrefix.prepend
    CollectAxioms.collect ``TreeThree.GuardPrefix.actual
    CollectAxioms.collect ``TreeThree.PrefixWidth.surplus
    CollectAxioms.collect ``TreeThree.PrefixWidth.scoreGap
    CollectAxioms.collect ``TreeThree.GraftRows.bound
    CollectAxioms.collect ``TreeThree.GraftRows.actual
    CollectAxioms.collect ``TreeThree.GraftWidth.surplus
    CollectAxioms.collect ``TreeThree.GraftWidth.reserve
    CollectAxioms.collect ``TreeThree.GraftWidth.capacity
    CollectAxioms.collect ``TreeThree.ArmReplay.replay
    CollectAxioms.collect ``TreeThree.BinaryDelay.delay
    CollectAxioms.collect ``TreeThree.BinaryDelay.forced
    CollectAxioms.collect ``TreeThree.BinaryDelay.actual
    CollectAxioms.collect ``TreeThree.BinaryDelay.nextThree
    CollectAxioms.collect ``TreeThree.BinaryDelay.atStart
    CollectAxioms.collect ``TreeThree.FourthFan.fan
    CollectAxioms.collect ``TreeThree.FourthFan.Fan.avoidTwo
    CollectAxioms.collect ``TreeThree.VectorRun.vector
    CollectAxioms.collect ``TreeThree.VectorPlay.bound
    CollectAxioms.collect ``TreeThree.VectorPlay.actual
    CollectAxioms.collect ``TreeThree.VectorWidth.surplus
    CollectAxioms.collect ``TreeThree.VectorWidth.reserve
    CollectAxioms.collect ``TreeThree.VectorWidth.capacity
    CollectAxioms.collect ``TreeThree.NestLetters.alphabet
    CollectAxioms.collect ``TreeThree.NestGrowth.covers
    CollectAxioms.collect ``TreeThree.NestRun.stages
    CollectAxioms.collect ``TreeThree.NestRun.launch
    CollectAxioms.collect ``TreeThree.NestRun.bound
    CollectAxioms.collect ``TreeThree.NestRun.actual
    CollectAxioms.collect ``TreeThree.NestWidth.firstPhase
    CollectAxioms.collect ``TreeThree.NestWidth.surplus
    CollectAxioms.collect ``TreeThree.NestWidth.reserve
    CollectAxioms.collect ``TreeThree.NestWidth.capacity
    CollectAxioms.collect ``TreeThree.MixCode.longer
    CollectAxioms.collect ``TreeThree.OneArm.forced
    CollectAxioms.collect ``TreeThree.OneArm.actual
    CollectAxioms.collect ``TreeThree.FullCode.compileStrict
    CollectAxioms.collect ``TreeThree.StarWarm.actual
    CollectAxioms.collect ``TreeThree.StarHigh.high
    CollectAxioms.collect ``TreeThree.StarHigh.forced
    CollectAxioms.collect ``TreeThree.StarSpare.split
    CollectAxioms.collect ``TreeThree.StarTypes.actual
    CollectAxioms.collect ``TreeThree.StarChoice.choose
    CollectAxioms.collect ``TreeThree.StarOpening.first
    CollectAxioms.collect ``TreeThree.StarOpening.next
    CollectAxioms.collect ``TreeThree.StarOpening.six
    CollectAxioms.collect ``TreeThree.StarOpening.actual
    CollectAxioms.collect ``TreeThree.StarBridge.actual
    CollectAxioms.collect ``TreeThree.StarOpening.uppercase
    CollectAxioms.collect ``TreeThree.StarDelay.early
    CollectAxioms.collect ``TreeThree.StarDelay.forced
    CollectAxioms.collect ``TreeThree.StarDelay.target
    CollectAxioms.collect ``TreeThree.StarDelay.two
    CollectAxioms.collect ``TreeThree.MiddleDelay.early
    CollectAxioms.collect ``TreeThree.MiddleDelay.forced
    CollectAxioms.collect ``TreeThree.StarSizes.second
    CollectAxioms.collect ``TreeThree.StarList.thirteen
    CollectAxioms.collect ``TreeThree.StarList.second
    CollectAxioms.collect ``TreeThree.StarList.uppercase
    CollectAxioms.collect ``TreeThree.MixedDelay.early
    CollectAxioms.collect ``TreeThree.MixedDelay.forced
    CollectAxioms.collect ``TreeThree.MixedList.eleven
    CollectAxioms.collect ``TreeThree.MixedList.second
    CollectAxioms.collect ``TreeThree.MixedList.uppercase
    CollectAxioms.collect ``TreeThree.PrefixReplay.Code.early
    CollectAxioms.collect ``TreeThree.PrefixReplay.Delayed.forced
    CollectAxioms.collect ``TreeThree.SevenKit.path
    CollectAxioms.collect ``TreeThree.SevenKit.spine
    CollectAxioms.collect ``TreeThree.SevenKit.Kit.compare
    CollectAxioms.collect ``TreeThree.StarObstruction.obstruction
    CollectAxioms.collect ``TreeThree.SevenTarget.code
    CollectAxioms.collect ``TreeThree.SevenWarm.path
    CollectAxioms.collect ``TreeThree.SevenWarm.spine
    CollectAxioms.collect ``TreeThree.SevenList.delay
    CollectAxioms.collect ``TreeThree.SevenList.forced
    CollectAxioms.collect ``TreeThree.SevenList.seven
    CollectAxioms.collect ``TreeThree.SevenList.second
    CollectAxioms.collect ``TreeThree.SevenList.uppercase
    CollectAxioms.collect ``TreeThree.UnaryCube.code
    CollectAxioms.collect ``TreeThree.UnaryWarm.actual
    CollectAxioms.collect ``TreeThree.SixList.delayed
    CollectAxioms.collect ``TreeThree.SixList.forced
    CollectAxioms.collect ``TreeThree.SixList.six
    CollectAxioms.collect ``TreeThree.SixList.second
    CollectAxioms.collect ``TreeThree.SixList.uppercase
    CollectAxioms.collect ``TreeThree.WordObstruction.obstruction
    CollectAxioms.collect ``TreeThree.WordObstruction.escape
    CollectAxioms.collect ``TreeThree.SixTests.compare
    CollectAxioms.collect ``TreeThree.SixTests.lookup
    CollectAxioms.collect ``TreeThree.SixTests.ready
    CollectAxioms.collect ``TreeThree.SixTests.response
    CollectAxioms.collect ``TreeThree.SixTests.determine
    CollectAxioms.collect ``TreeThree.SixTests.recover
    CollectAxioms.collect ``TreeThree.SixTests.same
    CollectAxioms.collect ``TreeThree.Slot.exchange
    CollectAxioms.collect ``TreeThree.Slot.delayed
    CollectAxioms.collect ``TreeThree.Slot.forced
    CollectAxioms.collect ``TreeThree.Slot.both
    CollectAxioms.collect ``TreeThree.Slot.minimum
    CollectAxioms.collect ``TreeThree.Slot.minimumForced
    CollectAxioms.collect ``TreeThree.Slot.noMinimum
    CollectAxioms.collect ``TreeThree.ExtraWarm.actual
    CollectAxioms.collect ``TreeThree.Extra.splitMiss
    CollectAxioms.collect ``TreeThree.Extra.Pair.back
    CollectAxioms.collect ``TreeThree.Extra.Image.reflect
    CollectAxioms.collect ``TreeThree.Extra.Image.price
    CollectAxioms.collect ``TreeThree.Extra.code
    CollectAxioms.collect ``TreeThree.Extra.delayed
    CollectAxioms.collect ``TreeThree.Extra.forced
    CollectAxioms.collect ``TreeThree.Extra.question
    CollectAxioms.collect ``TreeThree.Extra.two
    CollectAxioms.collect ``TreeThree.TwoRows.arms
    CollectAxioms.collect ``TreeThree.TwoRows.larger
    CollectAxioms.collect ``TreeThree.TwoRows.second
    CollectAxioms.collect ``TreeThree.TwoRows.answers
    CollectAxioms.collect ``TreeThree.TwoRows.uppercase
    CollectAxioms.collect ``TreeThree.JointWarm.actual
    CollectAxioms.collect ``TreeThree.JointQuiet.choose
    CollectAxioms.collect ``TreeThree.JointQuiet.Image.reflect
    CollectAxioms.collect ``TreeThree.JointQuiet.code
    CollectAxioms.collect ``TreeThree.UpperPack.make
    CollectAxioms.collect ``TreeThree.JointPack.Kit.reflect
    CollectAxioms.collect ``TreeThree.JointPack.Kit.separate
    CollectAxioms.collect ``TreeThree.JointPack.plain
    CollectAxioms.collect ``TreeThree.JointPack.upper
    CollectAxioms.collect ``TreeThree.JointForce.exchange
    CollectAxioms.collect ``TreeThree.JointForce.add
    CollectAxioms.collect ``TreeThree.JointForce.repeatCode
    CollectAxioms.collect ``TreeThree.JointForce.marked
    CollectAxioms.collect ``TreeThree.JointForce.out
    CollectAxioms.collect ``TreeThree.JointForce.second
    CollectAxioms.collect ``TreeThree.JointForce.answers
    CollectAxioms.collect ``TreeThree.ThirdShape.pick
    CollectAxioms.collect ``TreeThree.JointForce.delay
    CollectAxioms.collect ``TreeThree.JointForce.forced
    CollectAxioms.collect ``TreeThree.JointForce.thirdCost
    CollectAxioms.collect ``TreeThree.JointForce.third
    CollectAxioms.collect ``TreeThree.JointForce.uppercase
    CollectAxioms.collect ``TreeThree.FiveRows.play
    CollectAxioms.collect ``TreeThree.ChoiceArm.reflect
    CollectAxioms.collect ``TreeThree.ChoiceArm.separate
    CollectAxioms.collect ``TreeThree.UpperStar.star
    CollectAxioms.collect ``TreeThree.DoubleStar.twice
    CollectAxioms.collect ``TreeThree.DoubleStar.Star.double
    CollectAxioms.collect ``TreeThree.DoubleStar.Image.reflect
    CollectAxioms.collect ``TreeThree.DoubleStar.Image.price
    CollectAxioms.collect ``TreeThree.DoubleStar.Image.safe
    CollectAxioms.collect ``TreeThree.DoubleStar.chooseStar
    CollectAxioms.collect ``TreeThree.DoubleStar.replace
    CollectAxioms.collect ``TreeThree.DoubleStar.out
    CollectAxioms.collect ``TreeThree.DoubleStar.third
    CollectAxioms.collect ``TreeThree.DoubleStar.layerTwo
    CollectAxioms.collect ``TreeThree.DoubleStar.layerThree
    CollectAxioms.collect ``TreeThree.DoubleStar.uppercase
    CollectAxioms.collect ``TreeThree.TrioCutOpt.cut
    CollectAxioms.collect ``TreeThree.MarkedPay.big
    CollectAxioms.collect ``TreeThree.MarkedTrim.chain
    CollectAxioms.collect ``TreeThree.MarkedTrim.reserve
    CollectAxioms.collect ``TreeThree.MarkedCut.expand
    CollectAxioms.collect ``TreeThree.MarkedCut.filler
    CollectAxioms.collect ``TreeThree.MarkedCut.low
    CollectAxioms.collect ``TreeThree.MarkedCut.price
    CollectAxioms.collect ``TreeThree.MarkedCut.avoid
    CollectAxioms.collect ``TreeThree.MarkedCut.replay
    CollectAxioms.collect ``TreeThree.MarkedCut.affordable
    CollectAxioms.collect ``TreeThree.MarkedCut.atCut
    CollectAxioms.collect ``TreeThree.MarkedCut.split
    CollectAxioms.collect ``TreeThree.MarkedCut.Product.least
    CollectAxioms.collect ``TreeThree.MarkedCut.product
    CollectAxioms.collect ``TreeThree.MarkedCut.order
    CollectAxioms.collect ``TreeThree.MarkedCut.last
    CollectAxioms.collect ``TreeThree.MarkedCut.stages
    CollectAxioms.collect ``TreeThree.MarkedCut.length
    CollectAxioms.collect ``TreeThree.MiddleCut.expand
    CollectAxioms.collect ``TreeThree.MiddleCut.reserve
    CollectAxioms.collect ``TreeThree.MiddleCut.warm
    CollectAxioms.collect ``TreeThree.MiddlePacket.Hback
    CollectAxioms.collect ``TreeThree.MiddlePacket.Kback
    CollectAxioms.collect ``TreeThree.MiddlePacket.Image.make
    CollectAxioms.collect ``TreeThree.MiddlePacket.Image.price
    CollectAxioms.collect ``TreeThree.MiddlePacket.Image.separate
    CollectAxioms.collect ``TreeThree.MiddlePacket.Image.reflect
    CollectAxioms.collect ``TreeThree.MiddleCut.replay
    CollectAxioms.collect ``TreeThree.MiddleCut.fillerOrder
    CollectAxioms.collect ``TreeThree.MiddleCut.payRows
    CollectAxioms.collect ``TreeThree.MiddleCut.delayed
    CollectAxioms.collect ``TreeThree.MiddleCut.afford
    CollectAxioms.collect ``TreeThree.MiddleCut.split
    CollectAxioms.collect ``TreeThree.MiddleCut.many
    CollectAxioms.collect ``TreeThree.MiddleCut.stages
    CollectAxioms.collect ``TreeThree.MiddleCut.least
    CollectAxioms.collect ``TreeThree.MiddleCut.last
    CollectAxioms.collect ``TreeThree.MiddleCut.forcedAt
    CollectAxioms.collect ``TreeThree.MiddleCut.forced
    CollectAxioms.collect ``TreeThree.MiddleSingle.reserve
    CollectAxioms.collect ``TreeThree.MiddleSingle.replay
    CollectAxioms.collect ``TreeThree.MiddleSingle.affordable
    CollectAxioms.collect ``TreeThree.MiddleSingle.split
    CollectAxioms.collect ``TreeThree.MiddleSingle.encode
    CollectAxioms.collect ``TreeThree.MiddleSingle.decode
    CollectAxioms.collect ``TreeThree.MiddleSingle.maximum
    CollectAxioms.collect ``TreeThree.MiddleSingle.length
    CollectAxioms.collect ``TreeThree.MiddleSingle.factor
    CollectAxioms.collect ``TreeThree.MiddleCut.parts
    CollectAxioms.collect ``TreeThree.MiddleCut.endpoint
    CollectAxioms.collect ``TreeThree.MiddleCut.factor
    CollectAxioms.collect ``TreeThree.MiddleCut.length
    CollectAxioms.collect ``TreeThree.OneSpare.twoBack
    CollectAxioms.collect ``TreeThree.OneSpare.noUnary
    CollectAxioms.collect ``TreeThree.OneSpare.noTwo
    CollectAxioms.collect ``TreeThree.OneSpare.prefixPlay
    CollectAxioms.collect ``TreeThree.OneSpare.supply
    CollectAxioms.collect ``TreeThree.OneSpare.actual
    CollectAxioms.collect ``TreeThree.PairStart.first
    CollectAxioms.collect ``TreeThree.PairStart.warmSpec
    CollectAxioms.collect ``TreeThree.PairStart.supply
    CollectAxioms.collect ``TreeThree.PairStart.run
    CollectAxioms.collect ``TreeThree.PairStart.delayed
    CollectAxioms.collect ``TreeThree.PairStart.split
    CollectAxioms.collect ``TreeThree.PairStart.factor
    CollectAxioms.collect ``TreeThree.PairStart.scarce
    CollectAxioms.collect ``TreeThree.PairStart.sharp
    CollectAxioms.collect ``TreeThree.MiddleCut.replayImages
    CollectAxioms.collect ``TreeThree.PairStart.runPrefix
    CollectAxioms.collect ``TreeThree.LeastUpper.replay
    CollectAxioms.collect ``TreeThree.LeastUpper.warm
    CollectAxioms.collect ``TreeThree.LeastUpper.split
    CollectAxioms.collect ``TreeThree.LeastUpper.fixedMaximum
    CollectAxioms.collect ``TreeThree.LeastUpper.length
    CollectAxioms.collect ``TreeThree.OneCover.replay
    CollectAxioms.collect ``TreeThree.OneCover.exclude
    CollectAxioms.collect ``TreeThree.OneCover.opening
    CollectAxioms.collect ``TreeThree.OneCover.reduce
    CollectAxioms.collect ``TreeThree.OneCover.row
    CollectAxioms.collect ``TreeThree.OneCover.length
    CollectAxioms.collect ``TreeThree.OneCover.twoRows
    CollectAxioms.collect ``TreeThree.OneCover.twoLength
    CollectAxioms.collect ``TreeThree.UpperSteps.actual
    CollectAxioms.collect ``TreeThree.UpperSteps.choices
    CollectAxioms.collect ``TreeThree.UpperSteps.thinOrder
    CollectAxioms.collect ``TreeThree.UpperSteps.thinOpt
    CollectAxioms.collect ``TreeThree.UpperSteps.rows
    CollectAxioms.collect ``TreeThree.UpperSteps.longer
    CollectAxioms.collect ``TreeThree.UpperSteps.openAfter
    CollectAxioms.collect ``TreeThree.UpperSteps.stages
    CollectAxioms.collect ``TreeThree.UpperSteps.fourth
    CollectAxioms.collect ``TreeThree.UpperSteps.fourthCost
    CollectAxioms.collect ``TreeThree.UpperSteps.uppercase
    CollectAxioms.collect ``TreeThree.SideSteps.front
    CollectAxioms.collect ``TreeThree.SideSteps.allTips
    CollectAxioms.collect ``TreeThree.SideSteps.alternatives
    CollectAxioms.collect ``TreeThree.SideSteps.bareRow
    CollectAxioms.collect ``TreeThree.SideSteps.longer
    CollectAxioms.collect ``TreeThree.SideSteps.first
    CollectAxioms.collect ``TreeThree.SideSteps.peel
    CollectAxioms.collect ``TreeThree.SideSteps.stages
    CollectAxioms.collect ``TreeThree.SideSteps.fifth
    CollectAxioms.collect ``TreeThree.SideSteps.length
    CollectAxioms.collect ``TreeThree.SideSteps.fifthCost
    CollectAxioms.collect ``TreeThree.SideSteps.uppercase
    CollectAxioms.collect ``TreeThree.SingleSide.view
    CollectAxioms.collect ``TreeThree.SingleSide.form
    CollectAxioms.collect ``TreeThree.SingleSide.order
    CollectAxioms.collect ``TreeThree.SingleSide.classOf
    CollectAxioms.collect ``TreeThree.SingleSide.start
    CollectAxioms.collect ``TreeThree.SingleSide.split
    CollectAxioms.collect ``TreeThree.SingleSide.length
    CollectAxioms.collect ``TreeThree.SingleSide.choose
    CollectAxioms.collect ``TreeThree.FivePair.spec
    CollectAxioms.collect ``TreeThree.FivePair.stages
    CollectAxioms.collect ``TreeThree.FivePair.product
    CollectAxioms.collect ``TreeThree.FivePair.factor
    CollectAxioms.collect ``TreeThree.SingleSide.attain
    CollectAxioms.collect ``TreeThree.SingleSide.sixthSeventh
    CollectAxioms.collect ``TreeThree.SingleSide.rows
    CollectAxioms.collect ``TreeThree.SingleSide.uppercase
    CollectAxioms.collect ``TreeThree.StrictSeeds.oneOf
    CollectAxioms.collect ``TreeThree.StrictSeeds.opening
    CollectAxioms.collect ``TreeThree.StrictSeeds.unique
    CollectAxioms.collect ``TreeThree.StrictSeeds.legal
    CollectAxioms.collect ``TreeThree.StrictSeeds.count
    CollectAxioms.collect ``TreeThree.StrictSeeds.occurs
    CollectAxioms.collect ``TreeThree.StrictSeeds.onlySpike
    CollectAxioms.collect ``TreeThree.StrictSeeds.recognize
    CollectAxioms.collect ``TreeThree.InsideTerminal.back
    CollectAxioms.collect ``TreeThree.InsideGroup.compile
    CollectAxioms.collect ``TreeThree.InsideRay.compile
    CollectAxioms.collect ``TreeThree.InsideWarm.supply
    CollectAxioms.collect ``TreeThree.Inside.labelBack
    CollectAxioms.collect ``TreeThree.Inside.choose
    CollectAxioms.collect ``TreeThree.Inside.Image.bound
    CollectAxioms.collect ``TreeThree.Inside.Image.back
    CollectAxioms.collect ``TreeThree.Inside.replay
    CollectAxioms.collect ``TreeThree.Inside.improve
    CollectAxioms.collect ``TreeThree.Inside.strictFirst
    CollectAxioms.collect ``TreeThree.Inside.first
    CollectAxioms.collect ``TreeThree.Inside.omitted
    CollectAxioms.collect ``TreeThree.Inside.rest
    CollectAxioms.collect ``TreeThree.Inside.after
    CollectAxioms.collect ``TreeThree.Inside.length
    CollectAxioms.collect ``TreeThree.Inside.firstFixed
    CollectAxioms.collect ``TreeThree.Inside.three
    CollectAxioms.collect ``TreeThree.Inside.uppercase
    CollectAxioms.collect ``TreeThree.InsideNext.full
    CollectAxioms.collect ``TreeThree.InsideNext.price
    CollectAxioms.collect ``TreeThree.InsideDepth.enough
    CollectAxioms.collect ``TreeThree.InsideDepth.continuation
    CollectAxioms.collect ``TreeThree.InsideDepth.allFunds
    CollectAxioms.collect ``TreeThree.InsideDepth.Full.cost
    CollectAxioms.collect ``TreeThree.InsideDepth.Full.middle
    CollectAxioms.collect ``TreeThree.InsideDepth.contains
    CollectAxioms.collect ``TreeThree.InsideDepth.middle
    CollectAxioms.collect ``TreeThree.InsideDepth.fixed
    CollectAxioms.collect ``TreeThree.InsideDepth.five
    CollectAxioms.collect ``TreeThree.InsideDepth.uppercase
    CollectAxioms.collect ``TreeThree.InsideDepth.inAll
    CollectAxioms.collect ``TreeThree.FanCut.code
    CollectAxioms.collect ``TreeThree.FanCut.bound
    CollectAxioms.collect ``TreeThree.FanCut.pay
    CollectAxioms.collect ``TreeThree.FanCut.exactSingle
    CollectAxioms.collect ``TreeThree.FanCut.exactPair
    CollectAxioms.collect ``TreeThree.FanCut.exactRest
    CollectAxioms.collect ``TreeThree.FanCut.forced
    CollectAxioms.collect ``TreeThree.FanCut.mandatory
    CollectAxioms.collect ``TreeThree.FanCut.fixedRow
    CollectAxioms.collect ``TreeThree.FanCut.pairRow
    CollectAxioms.collect ``TreeThree.FanCut.five
    CollectAxioms.collect ``TreeThree.FanCut.uppercase
    CollectAxioms.collect ``TreeThree.AfterSpike.common
    CollectAxioms.collect ``TreeThree.AfterSpike.eight
    CollectAxioms.collect ``TreeThree.AfterSpike.uniquePartner
    CollectAxioms.collect ``TreeThree.AfterSpike.warmSupply
    CollectAxioms.collect ``TreeThree.AfterSpike.Render.back
    CollectAxioms.collect ``TreeThree.AfterSpike.fourfold
    CollectAxioms.collect ``TreeThree.AfterSpike.defeat
    CollectAxioms.collect ``TreeThree.AfterSpike.encoders
    CollectAxioms.collect ``TreeThree.AfterSpike.forced
    CollectAxioms.collect ``TreeThree.AfterSpike.firstTwo
    CollectAxioms.collect ``TreeThree.AfterSpike.length
    CollectAxioms.collect ``TreeThree.AfterSpike.classify
    CollectAxioms.collect ``TreeThree.AfterSpike.firstTwoFixed
    CollectAxioms.collect ``TreeThree.AfterSpike.ninthSize
    CollectAxioms.collect ``TreeThree.AfterSpike.four
    CollectAxioms.collect ``TreeThree.AfterSpike.allNine
    CollectAxioms.collect ``TreeThree.AfterSpike.uppercase
    CollectAxioms.collect ``TreeThree.AfterSpike.openSlot
    CollectAxioms.collect ``TreeThree.AfterSpike.highSupply
    CollectAxioms.collect ``TreeThree.AfterSpike.trim
    CollectAxioms.collect ``TreeThree.AfterSpike.fillers
    CollectAxioms.collect ``TreeThree.AfterSpike.moveHigh
    CollectAxioms.collect ``TreeThree.AfterSpike.Gate.wait
    CollectAxioms.collect ``TreeThree.AfterSpike.Gate.affordable
    CollectAxioms.collect ``TreeThree.AfterSpike.firstReach
    CollectAxioms.collect ``TreeThree.AfterSpike.cutAt
    CollectAxioms.collect ``TreeThree.AfterSpike.longDelay
    CollectAxioms.collect ``TreeThree.AfterSpike.delayStart
    CollectAxioms.collect ``TreeThree.AfterSpike.delayLength
    CollectAxioms.collect ``TreeThree.AfterSpike.firstFour
    CollectAxioms.collect ``TreeThree.AfterSpike.firstFourFixed
    CollectAxioms.collect ``TreeThree.AfterSpike.threeEleven
    CollectAxioms.collect ``TreeThree.AfterSpike.allEleven
    CollectAxioms.collect ``TreeThree.AfterSpike.uppercaseNext
    CollectAxioms.collect ``TreeThree.AfterSpike.guardFillers
    CollectAxioms.collect ``TreeThree.AfterSpike.sectorLimit
    CollectAxioms.collect ``TreeThree.AfterSpike.Sector.split
    CollectAxioms.collect ``TreeThree.AfterSpike.Pivot.cut
    CollectAxioms.collect ``TreeThree.AfterSpike.Sector.phase
    CollectAxioms.collect ``TreeThree.AfterSpike.Sector.delay
    CollectAxioms.collect ``TreeThree.AfterSpike.sectorExtend
    CollectAxioms.collect ``TreeThree.AfterSpike.sectorWide
    CollectAxioms.collect ``TreeThree.AfterSpike.sevenSupply
    CollectAxioms.collect ``TreeThree.AfterSpike.seventh
    CollectAxioms.collect ``TreeThree.AfterSpike.fifthAndSixth
    CollectAxioms.collect ``TreeThree.AfterSpike.whole
    CollectAxioms.collect ``TreeThree.AfterSpike.sevenStart
    CollectAxioms.collect ``TreeThree.AfterSpike.restoreScore
    CollectAxioms.collect ``TreeThree.AfterSpike.sectorLength
    CollectAxioms.collect ``TreeThree.AfterSpike.threeFourteen
    CollectAxioms.collect ``TreeThree.AfterSpike.allFourteen
    CollectAxioms.collect ``TreeThree.AfterSpike.uppercaseSector
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalCovers
    CollectAxioms.collect ``TreeThree.AfterSpike.eighthSupply
    CollectAxioms.collect ``TreeThree.AfterSpike.eighthPair
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalFill
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalTrim
    CollectAxioms.collect ``TreeThree.AfterSpike.LastSlot.move
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalCut
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalSplit
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalRowLength
    CollectAxioms.collect ``TreeThree.AfterSpike.terminalLength
    CollectAxioms.collect ``TreeThree.AfterSpike.upperTwo
    CollectAxioms.collect ``TreeThree.AfterSpike.eightStart
    CollectAxioms.collect ``TreeThree.AfterSpike.threeFifteen
    CollectAxioms.collect ``TreeThree.AfterSpike.allFifteen
    CollectAxioms.collect ``TreeThree.AfterSpike.uppercaseTerminal
    CollectAxioms.collect ``TreeThree.ShiftTax.concatenate
    CollectAxioms.collect ``TreeThree.ShiftTax.capacity
    CollectAxioms.collect ``TreeThree.ShiftTax.upper
    CollectAxioms.collect ``TreeThree.ShiftTax.paid
    CollectAxioms.collect ``TreeThree.ShiftTax.strict
    CollectAxioms.collect ``TreeThree.ShiftTax.arithmetic
    CollectAxioms.collect ``TreeThree.GuardTriple.actual
    CollectAxioms.collect ``TreeThree.GuardWidth.capacity
    CollectAxioms.collect ``TreeThree.GuardWidth.advancement
    CollectAxioms.collect ``TreeThree.GuardWidth.longerClock
    CollectAxioms.collect ``TreeThree.TaxLeap.paid
    CollectAxioms.collect ``TreeThree.TaxLeap.Diagonal.paid
    CollectAxioms.collect ``TreeThree.TaxLeap.Diagonal.arithmeticFull
    CollectAxioms.collect ``TreeThree.TaxLeap.Diagonal.full
    CollectAxioms.collect ``TreeThree.TaxLeap.Diagonal.upper
    CollectAxioms.collect ``TreeThree.TaxLeap.Diagonal.arithmetic
    CollectAxioms.collect ``TreeThree.Profile.Maxed.above
    CollectAxioms.collect ``TreeThree.TagPeak.atClosure
    CollectAxioms.collect ``TreeThree.TagPeak.iffNext
    CollectAxioms.collect ``TreeThree.TagPeak.probes
    CollectAxioms.collect ``TreeThree.TagPeak.onlyOne
    CollectAxioms.collect ``TreeThree.TagPeak.actual
    CollectAxioms.collect ``TreeThree.RayShape.criterion
    CollectAxioms.collect ``TreeThree.TagExact.localTest
    CollectAxioms.collect ``TreeThree.TagExact.actual
    CollectAxioms.collect ``TreeThree.TagExact.pairSolved
    CollectAxioms.collect ``TreeThree.TagExact.parity
    CollectAxioms.collect ``TreeThree.TrioNext.paidIff
    CollectAxioms.collect ``TreeThree.TrioNext.tagged
    CollectAxioms.collect ``TreeThree.TrioNext.actual
    CollectAxioms.collect ``TreeThree.TrioNext.adaptive
    CollectAxioms.collect ``TreeThree.ExtraWidth.comparison
    CollectAxioms.collect ``TreeThree.ScoreRun.rounded
    CollectAxioms.collect ``TreeThree.TaxNext.growth
    CollectAxioms.collect ``TreeThree.TaxNext.comparison
    CollectAxioms.collect ``TreeThree.TaxNext.arithmetic
    CollectAxioms.collect ``TreeThree.TrioMore.length
    CollectAxioms.collect ``TreeThree.TrioMore.sizes
    CollectAxioms.collect ``TreeThree.TrioMore.pairSpec
    CollectAxioms.collect ``TreeThree.TrioMore.tripleSpec
    CollectAxioms.collect ``TreeThree.PhaseBudget.comparison
    CollectAxioms.collect ``TreeThree.PhaseBudget.fixed
    CollectAxioms.collect ``TreeThree.DoubleTax.comparison
    CollectAxioms.collect ``TreeThree.DoubleTax.arithmetic
    CollectAxioms.collect ``TreeThree.DoubleTax.repeated
    CollectAxioms.collect ``TreeThree.Trio.comparison
    CollectAxioms.collect ``TreeThree.Trio.arithmetic
    CollectAxioms.collect ``TreeThree.Trio.sizes
    CollectAxioms.collect ``TreeThree.Trio.length
    CollectAxioms.collect ``TreeThree.Repeated.comparison
    CollectAxioms.collect ``TreeThree.Repeated.arithmetic
    CollectAxioms.collect ``TreeThree.PureFinal.fixed
    CollectAxioms.collect ``TreeThree.PureFinal.interval
    CollectAxioms.collect ``TreeThree.HyperBound.comparison
    CollectAxioms.collect ``TreeThree.HyperCompare.spreadTo
    CollectAxioms.collect ``TreeThree.DiagonalNext.comparison
    CollectAxioms.collect ``TreeThree.DiagonalNext.growth
    CollectAxioms.collect ``TreeThree.DiagonalNext.steps
    CollectAxioms.collect ``TreeThree.BoostNext.comparison
    CollectAxioms.collect ``TreeThree.BoostNext.growth
    CollectAxioms.collect ``TreeThree.BoostNext.steps
    CollectAxioms.collect ``TreeThree.BoostNext.cheap
    CollectAxioms.collect ``TreeThree.SafeBoost.comparison
    CollectAxioms.collect ``TreeThree.SafeBoost.steps
    CollectAxioms.collect ``TreeThree.SafeBoost.growth
    CollectAxioms.collect ``TreeThree.SafeBound.comparison
    CollectAxioms.collect ``TreeThree.SafeBound.growth
    CollectAxioms.collect ``TreeThree.HighFan.comparison
    CollectAxioms.collect ``TreeThree.HighFan.distance
    CollectAxioms.collect ``TreeThree.FanGuard.comparison
    CollectAxioms.collect ``TreeThree.FanGuard.distance
    CollectAxioms.collect ``TreeThree.Guard.comparison
    CollectAxioms.collect ``TreeThree.Guard.distance
    CollectAxioms.collect ``TreeThree.AfterBand.comparison
    CollectAxioms.collect ``TreeThree.AfterBand.distance
    CollectAxioms.collect ``TreeThree.Segment.comparison
    CollectAxioms.collect ``TreeThree.Band.comparison
    CollectAxioms.collect ``TreeThree.Band.distance
    CollectAxioms.collect ``TreeThree.BandTail.comparison
    CollectAxioms.collect ``TreeThree.BandTail.distance
    CollectAxioms.collect ``TreeThree.Spine.factor
    CollectAxioms.collect ``TreeThree.Spine.gap
    CollectAxioms.collect ``TreeThree.Spine.comparison
    CollectAxioms.collect ``TreeThree.Goucher.comparison
    CollectAxioms.collect ``TreeThree.Surplus.comparison : CollectAxioms.M Unit).run env).run {}
  let mut counts : Std.HashMap Name (Nat × Nat) := {}
  for c in s.visited do
    let some ci := env.find? c | throwError "missing constant {c}"
    let some idx := env.getModuleIdxFor? c | throwError "unmapped module for {c}"
    let md := env.header.moduleNames[idx.toNat]!
    let (all, thms) := counts.getD md (0, 0)
    let isThm := match ci with | .thmInfo _ => 1 | _ => 0
    counts := counts.insert md (all+1, thms+isThm)
  for (md, tot, thms) in counts.toList.mergeSort (fun a b => Name.quickLt a.1 b.1) do
    IO.println s!"USED {md} {tot} {thms}"
