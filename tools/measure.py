"""Run with Python 3 from the repository root.
The input is Lean's output from Measure.lean in work/deps.log.
"""
from pathlib import Path
import re
base = Path('work')
src = {p.relative_to('src').with_suffix('').as_posix().replace('/','.'):p for p in Path('src').rglob('*.lean')}
local = {p.with_suffix('').as_posix().replace('/','.'):p for p in Path('TreeThree').rglob('*.lean')}
local['TreeThree'] = Path('TreeThree.lean')
module = src | local | {'Check':Path('Check.lean'), 'CheckWeak':Path('CheckWeak.lean'), 'Measure':Path('tools/Measure.lean')}
assert all(f.is_file() for f in module.values())
code = {m:p.read_text() for m,p in module.items()}
dedicated = {m for m in local if m.startswith('TreeThree.Goucher') or m == 'TreeThree.Surplus'}
spines = {m for m in local if m.startswith('TreeThree.Spine')}
segments = {m for m in local if m.startswith('TreeThree.Segment')}
bands = {m for m in local if m.startswith('TreeThree.Band')}
sweeps = {m for m in local if m.startswith('TreeThree.AfterBand')}
guarded_rows = {m for m in local if m.startswith(('TreeThree.GuardPair','TreeThree.GuardTriple','TreeThree.GuardWidth','TreeThree.GuardPrefix','TreeThree.PrefixWidth','TreeThree.Graft','TreeThree.Vector'))} | {'TreeThree.'+m for m in 'NestLetters NestCost NestGrowth NestFill NestRun NestPlay NestWidth'.split()}
guards = {m for m in local if m.startswith('TreeThree.Guard') and m != 'TreeThree.GuardWindow'} - guarded_rows
fans = {m for m in local if m.startswith('TreeThree.FanGuard')}
highfans = {m for m in local if m.startswith('TreeThree.HighFan')}
safe = {m for m in local if m.startswith(('TreeThree.Safe','TreeThree.T5')) and not m.startswith('TreeThree.T5Short')}
boost = {m for m in local if m.startswith('TreeThree.BoostNext')}
second = {m for m in local if m.startswith('TreeThree.DiagonalNext') and m not in {'TreeThree.DiagonalNextMarker','TreeThree.DiagonalNextWindow'}}
hyper = {m for m in local if m.startswith('TreeThree.Hyper')
         and m not in {'TreeThree.HyperWindow', 'TreeThree.HyperBridge', 'TreeThree.HyperFinal', 'TreeThree.HyperCycles'}}
pure = {'TreeThree.'+m for m in ('WidePure','PureBudget','PureGrowth','PureLevels','PureFinal')}
width = {m for m in local if m.startswith('TreeThree.WidthBoost')}
dedicated |= width | pure | hyper | second | boost | highfans | safe | fans | spines | segments | bands | sweeps | guards
def row(label, keys):
    text = ''.join(code[k]+'\n' for k in keys)
    lines = sum(len(code[k].splitlines()) for k in keys)
    nonblank = sum(bool(t.strip()) for t in text.splitlines())
    statements = re.findall(r'^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+\S+',text,re.M)
    print(f'{label:35} {len(keys):4,} {lines:8,} {nonblank:9,} {len(statements):8,}')
print('Source scope                        Files    Lines  Nonblank   Thm/lem')
for k in sorted(dedicated): row(k,[k])
row('Variable-depth extension',spines)
row('Segment extension',segments)
row('Ranked bands and final counters',bands)
row('Repeated sweeps',sweeps)
row('Guards',guards)
row('Fan widths',fans)
row('Outer fans',highfans)
row('Common continuations',safe)
row('Diagonal replay',boost)
row('Second diagonal',second)
row('Nested replays',hyper)
row('Green side game and comparison',pure)
row('Repeated side games',width)
row('Lower bound, dedicated',dedicated)
row('Ninth move and tie', {m for m in local if m.startswith(('TreeThree.Nine','TreeThree.Ninth','TreeThree.Twin')) and m != 'TreeThree.TwinInterval' and not m.startswith('TreeThree.TwinRun')})
row('Single shift and prior interval', {m for m in local if m.startswith('TreeThree.UpperGhost') or m == 'TreeThree.TwinInterval'})
row('Repeated inversions and interval', {m for m in local if m.startswith(('TreeThree.UpperShift','TreeThree.UpperIter')) or m == 'TreeThree.Repeated'})
row('Three marked phases and turn ten', {m for m in local if m.startswith(('TreeThree.MarkedNext','TreeThree.SimplePhase','TreeThree.Ten')) or m in {'TreeThree.OpenFormula','TreeThree.SharedFinish','TreeThree.GreenForests'}})
row('Turn eleven and the one-colour block', {m for m in local if m.startswith(('TreeThree.Eleven','TreeThree.QuadPhase','TreeThree.GreenStem'))})
row('Turn twelve and the partition game', {m for m in local if m.startswith(('TreeThree.Twelve','TreeThree.Young','TreeThree.StarFirst'))})
row('Weak tree(3) and the transition', {m for m in local if m.startswith('TreeThree.Weak')})
row('Duplicated and nested markers', {m for m in local if m.startswith(('TreeThree.TwinRun','TreeThree.NestedRun'))})
row('Three stages and interval', {m for m in local if m.startswith('TreeThree.Trio') and not m.startswith(('TreeThree.TrioMore','TreeThree.TrioNext'))})
row('Six compulsory blocks', {m for m in local if m.startswith('TreeThree.TrioMore')})
row('Two-stage lower reserve', {'TreeThree.PhaseBudget'})
row('Diagonal upper inversion', {'TreeThree.DoubleTax'})
row('Final replay and upper bound', {m for m in local if m.startswith('TreeThree.SelfPaid')})
row('Residual triple cutoffs', {m for m in local if m.startswith('TreeThree.TrioNext')})
row('Extra rows and score iteration', {'TreeThree.ExtraWidth', 'TreeThree.ScoreRun'})
row('Repeated upper charge', {'TreeThree.TaxNext'})
row('Path and star criterion', {m for m in local if m.startswith('TreeThree.Ray') and m != 'TreeThree.RayExtend'})
row('Forced triples and fourth move', {'TreeThree.'+m for m in ('ArmReplay','BinaryDelay','FourthFan')})
row('Three-star opening', {'TreeThree.'+m for m in 'FullCode FullSize MixPair MixReplay MixOrder MixCode OneArm StarWarmBase StarWarmPayload StarWarm StarHighKit StarHigh StarSpare StarChoice StarTypes StarTypesReplay StarOpening StarBridge StarFinal StarDelay MiddleDelay StarForms StarSizes StarList StarListFinal MixedCases MixedWarmBase MixedWarm MixedRank MixedUpper MixedImage MixedReplay MixedDelay MixedList PrefixReplay SevenPath SevenSpine SevenKit StarObstruction SevenTargetTypes SevenTargetImage SevenTarget SevenWarmRows SevenWarm SevenList UnaryCubeTypes UnaryCubeSpine UnaryCubeImage UnaryCube UnaryWarmBase UnaryWarmMark UnaryWarm SixList WordObstruction WordEscape SixCompare SixTable SixTests SlotTypes SlotImage SlotReplay SlotMinimum ExtraWarm ExtraSplit ExtraPair ExtraImage ExtraReflect ExtraReplay ExtraDelay TwoRows JointBase JointWarmArms JointWarmRows JointWarm JointQuietTypes JointQuietOne JointQuietReflect JointQuiet JointPack UpperBase UpperPack JointKit JointReflect JointMarked JointExchange JointCases JointSecond ThirdShape JointThird JointBridge FiveRows ChoiceArm UpperStar DoublePlay DoubleStarBase DoubleStarBack DoubleStarSafe DoubleStarTypes DoubleStar DoubleStarLayer DoubleStarBridge TrioCutOpt MarkedPay MarkedTrim MarkedBase MarkedLow MarkedQuiet MarkedOffer MarkedSplit MarkedProduct MarkedLength MiddleBase MiddleTrim MiddlePacketBase MiddlePacketOrder MiddlePacketImage MiddlePacket MiddleReplay MiddleRows MiddlePay MiddleOffer MiddleSplit MiddleEnd MiddleFree MiddleSingleBase MiddleSingleReplay MiddleSingleSplit MiddleSingle MiddleLength OneSpareBase OneSpare PairStartBase PairStartRows PairStartSupply PairStartSplit PairStartSharp LeastReplay LeastBase LeastWarm LeastRows LeastTrim LeastOffer LeastFixed OneCoverReplay OneCoverStart OneCoverOpen OneCoverRow OneCoverTwo UpperStepsBase UpperStepsChoice UpperStepsThin UpperStepsSmall UpperStepsLong UpperStepsFourth UpperStepsBridge SideStepsFront SideStepsTips SideStepsSmall SideStepsBare SideStepsLong SideStepsFirst SideStepsFifth SideStepsLength SideStepsBridge SingleSideBase SingleSideRay SingleSideClass SingleSideStart SingleSideSplit SingleSideTie FivePairLength FivePairProduct SingleSideSeparate SingleSideAttain SingleSideRows SingleSideBridge StrictSeeds StrictSeedsStart StrictSeedsTen StrictSeedsProbe InsideTerminal InsideBase InsideMarkers InsideRay InsideGroup InsideTags InsideImage InsideBack InsideReplay InsideWarmWide InsideWarmVariable InsideWarm InsideFirst InsideLength InsideFixed InsideBridge InsideNext InsideDepth InsideFull InsideFive InsideFiveBridge FanBase FanBound FanBudget FanChart FanCode FanCommon FanCompile FanFactor FanFinal FanFrame FanFrameSafe FanFrameSize FanHeader FanHeight FanHit FanLift FanNative FanOrder FanPartition FanPay FanPrice FanProject FanReflect FanRegular FanReplay FanRows FanState FanTags FanTests FanTestsRoot FanTestsRuns FanWrite FanWritten AfterSpikeArms AfterSpikeBack AfterSpikeBox AfterSpikeBridge AfterSpikeChange AfterSpikeCode AfterSpikeCodeStem AfterSpikeCodeTerminal AfterSpikeDefeat AfterSpikeDouble AfterSpikeFirst AfterSpikeFixed AfterSpikeForced AfterSpikeFour AfterSpikeImage AfterSpikeLift AfterSpikeLiftGroup AfterSpikeList AfterSpikeListExact AfterSpikePayload AfterSpikeRemaining AfterSpikeReplay AfterSpikeShort AfterSpikeSide AfterSpikeSpec AfterSpikeSupply AfterSpikeTree AfterSpikeWarm DelayBox DelayBridge DelayBridgeFixed DelayCost DelayCut DelayFill DelayFirst DelayHigh DelayMain DelayMove DelayPay DelayReplay DelayShift DelaySupply DelaySupplyArms DelayTrim SectorBridge SectorBridgeFixed SectorCharge SectorChoices SectorCost SectorDomain SectorExtend SectorLength SectorLimit SectorMain SectorMoved SectorOpen SectorPhase SectorPivot SectorReplay SectorSeeds SectorSeventh SectorSplit SectorSupply SectorTrim SectorVars TerminalBridge TerminalBridgeFixed TerminalBridgeMain TerminalCount TerminalCovers TerminalCoversBase TerminalCoversFull TerminalCut TerminalEighth TerminalEighthRows TerminalFill TerminalGuard TerminalLength TerminalMove TerminalPay TerminalSplit TerminalTrim'.split()})
row('Two moves and capped openings', {m for m in local if m.startswith(('TreeThree.Second','TreeThree.OpeningSix'))})
row('First move recovery', {m for m in local if m.startswith('TreeThree.TagPeak') or m == 'TreeThree.RayExtend'})
row('Residual shape counts and order', {m for m in local if m.startswith('TreeThree.TagTail')})
row('One count for the suffix', {m for m in local if m.startswith('TreeThree.TagExact')})
row('Guarded rows',guarded_rows)
row('Variable-depth upper bounds',{m for m in local if m.startswith(('TreeThree.TaxLeap','TreeThree.ShiftTax'))})
row('Project extension',local)
row('Verification and measurement',['Check','CheckWeak','Measure'])
row('Imported Barstein source',src)
row('Core incl. imported files',module)
comparison = {p.stem:p for p in Path('comparison').glob('*.lean')}
code.update({m:p.read_text() for m,p in comparison.items()})
row('Separate TreeBounds comparison',comparison)
address = {p.stem:p for p in Path('address').glob('*.lean')}
assert not address.keys() & comparison.keys()
code.update({m:p.read_text() for m,p in address.items()})
row('Separate address translation',address)
row('Total repository',module.keys() | comparison.keys() | address.keys())
imports=set()
def visit(m):
    if m not in module or m in imports: return
    imports.add(m)
    for child in re.findall(r'^import\s+(\S+)',code[m],re.M):
        visit(child)
visit('TreeThree.OpeningSixCap')
visit('TreeThree.SecondThird')
visit('TreeThree.GuardWidth')
visit('TreeThree.PrefixWidth')
visit('TreeThree.GraftWidth')
visit('TreeThree.VectorWidth')
visit('TreeThree.NestWidth')
visit('TreeThree.OneArm')
visit('TreeThree.StarFinal')
visit('TreeThree.StarListFinal')
visit('TreeThree.MixedList')
visit('TreeThree.StarObstruction')
visit('TreeThree.SixList')
visit('TreeThree.WordEscape')
visit('TreeThree.SixTests')
visit('TreeThree.SlotMinimum')
visit('TreeThree.TwoRows')
visit('TreeThree.JointBridge')
visit('TreeThree.DoubleStarLayer')
visit('TreeThree.DoubleStarBridge')
visit('TreeThree.MarkedLength')
visit('TreeThree.MiddleLength')
visit('TreeThree.OneSpare')
visit('TreeThree.PairStartSharp')
visit('TreeThree.OneCoverTwo')
visit('TreeThree.UpperStepsBridge')
visit('TreeThree.SideStepsBridge')
visit('TreeThree.SingleSideBridge')
visit('TreeThree.StrictSeedsProbe')
visit('TreeThree.InsideBridge')
visit('TreeThree.InsideNext')
visit('TreeThree.InsideFiveBridge')
visit('TreeThree.FanRows')
visit('TreeThree.AfterSpikeRemaining')
visit('TreeThree.AfterSpikeBridge')
visit('TreeThree.DelayBridge')
visit('TreeThree.SectorLength')
visit('TreeThree.SectorBridge')
visit('TreeThree.TerminalLength')
visit('TreeThree.TerminalBridge')
visit('TreeThree.SevenKit')
visit('TreeThree.ShiftTax')
visit('TreeThree.BinaryDelay')
visit('TreeThree.FourthFan')
visit('TreeThree.TaxLeapFinal')
visit('TreeThree.TagPeakFirst')
visit('TreeThree.TagExactFinal')
visit('TreeThree.ExtraWidth')
visit('TreeThree.ScoreRun')
visit('TreeThree.TaxNext')
visit('TreeThree.TrioNextAdaptive')
visit('TreeThree.TrioMoreNatural')
visit('TreeThree.PhaseBudget')
visit('TreeThree.DoubleTax')
visit('TreeThree.TrioInterval')
visit('TreeThree.Repeated')
visit('TreeThree.PureFinal')
visit('TreeThree.HyperSpread')
row('Local transitive imports incl. main',imports)
deps={}
for line in (base/'deps.log').read_text().splitlines():
    if line.startswith('USED '):
        _,md,total,thms=line.split()
        assert md not in deps
        deps[md]=int(total),int(thms)
assert pure | {'TreeThree.Repeated','TreeThree.WidthBoostRoll','TreeThree.UpperIterFinal','TreeThree.Goucher', 'TreeThree.SpineGap','TreeThree.BandTail','TreeThree.AfterBand','TreeThree.Guard','TreeThree.FanGuard','TreeThree.SafeBoost','TreeThree.HighFan','TreeThree.BoostNext','TreeThree.DiagonalNext','TreeThree.HyperBound','TreeThree.HyperSpread'} <= deps.keys() and (module.keys() & deps.keys()) <= imports
print('\nLean axiom traversal                Files    Decls  Thm info')
def used(label,keys):
    keys = set(keys) & deps.keys()
    tot=sum(deps[k][0] for k in keys)
    thm=sum(deps[k][1] for k in keys)
    print(f'{label:35} {len(keys):4,} {tot:8,} {thm:9,}')
used('Lower bound, dedicated',dedicated)
used('Other extension files',local.keys()-dedicated)
used('Imported Barstein source',src)
used('Library dependencies',deps.keys()-module.keys())
used('Total incl. libraries',deps)
print('\nPhysical source lines include whitespace and comments. Theorem/lemma counts')
print('are line-based estimates, including private declarations. The dependency')
print('traversal includes generated declarations, referenced types, bodies and')
print('inductive constructors, following Lean 4.19 CollectAxioms. Counts overlap')
print('across scopes. Generated declarations are not human-written lemmas.')
