# TREE(3) and the exact value of lowercase tree(3) in Lean 4

**The exact value of uppercase TREE(3) remains unknown.** [Lean now links fifteen consecutive moves](TreeThree/TerminalBridge.lean) in the first unresolved block through turn 844,424,930,131,986. The last move uses a one-vertex extension of the partner chosen two turns earlier. The [first pair game divides into two consecutive games](Sector.md). Every longest continuation finishes the first game with [one fixed tree and one variable tree](Terminal.md). The lengths remain unknown.

This split takes place inside the [two independently optimal games](MarkedBlock.md) that follow the first two moves of the block. [Five successive stretches contain the same compulsory family](InsideFive.md). Each single-tree stretch has [281,474,976,710,654 ordered levels](FanCut.md). The lengths of these stretches and the new pair games remain open.

**The global lower bound has increased.** A [new construction](NestBound.md) lets each counter run its own list of counters. It can also increase the nesting depth as play progresses. The first phase alone covers the previous reserve. [Lean verifies a strict improvement](comparison/NestClock.lean) while retaining the [smaller upper bound](Shift.md).

To see the scale, take the entire lower estimate $Z$ in [*Two bounds for TREE(3)*, 20 December 2026](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=2). Apply the growth rule $J=F_{\omega^3}$ below to $Z$. Keep feeding the answer back into the rule until you have done this **$Z$ times**. Even that falls short of our lower bound $L$.

$$
\underbrace{F_{\omega^3+1}(Z)}_{J\text{ applied }Z\text{ times to }Z}
< L \le \mathrm{TREE}(3) \le U < f_D(f_D(3)).
$$

The right side shows the manuscript's main upper bound. The upper bound $U$ also improves **every upper estimate in the family on [page 63](https://tree3-bounds.ryansim92.chatgpt.site/downloads/Two-Bounds-for-TREE3.pdf#page=63)**. The proof keeps the manuscript's two growth hierarchies distinct. The clock uses $F$ and the structural calculation uses $f$ with $D=S_3+S_0$.

[Upper bound](Shift.md) · [Lower bound](NestBound.md) · [Theorems in Lean](comparison/NestClock.lean) · [Previous bounds and conventions](Fresh.md) · [Verification](comparison/verification.txt) · [What remains to solve](Refinement.md#what-remains-after-the-one-colour-block)

**Lowercase tree(3) is exactly 844,424,930,131,960.** Use one colour. Draw a rooted tree with at most four vertices on turn one, five on turn two, six on turn three, and so on. No earlier tree may fit inside a later one, even if its edges stretch into paths. The number counts the most turns you can last.

[Giroux's Conjecture 10](https://arxiv.org/pdf/2601.19658#page=7) proposed this equality. [Dstty's 22 November 2026 release](https://github.com/Dstty/weak-tree3/blob/v2.0.0/lean/OpeningProgress.lean) already gives a complete Lean proof. See also the [6 December note and Python check](https://tree3-bounds.ryansim92.chatgpt.site/other-results/#weak-tree-three) and [another formal upper bound](https://github.com/bartoszkalinczuk/weak_tree_upper_bound/blob/982b728c97e84ca0869131f28390fb7d18c015f2/proofs/paper/tree3.tex). Our [Lean proof](CheckWeak.lean) verifies [attainment](TreeThree/GreenStem.lean) and [maximality](TreeThree/WeakExact.lean) without native evaluation. The application to the uppercase game is a separate statement.

**How do the games connect?** In [Friedman’s uppercase game](https://fomarchive.ugent.be/2006-March/010279.html) the 3 counts colours. Turn $i$ allows at most $i$ vertices. Every longest play contains a complete optimal lowercase game starting on turn twelve.

| Turn in uppercase TREE(3) | Number of vertices | What happens |
| ---: | ---: | --- |
| 12 | 12 | A single branch starts the one-colour game. |
| 844,424,930,131,971 | 9 | That branch has shrunk to a single leaf. |
| 844,424,930,131,972 | 844,424,930,131,972 | Three stars sit beside the four-vertex branch. The root and this branch account for five vertices. |
| 844,424,930,131,973 | 844,424,930,131,973 | The same four-vertex branch stays. Each of the three elongated stars has 281,474,976,710,656 vertices. |
| 844,424,930,131,974 | 844,424,930,131,974 | Two elongated stars remain. The third arm is a plain star on 281,474,976,710,657 vertices. |
| 844,424,930,131,975 | 844,424,930,131,975 | [Two elongated stars remain](FourthStar.md). The other arm is a star on 281,474,976,710,656 vertices with two successive parents above its centre. |
| 844,424,930,131,976 | 844,424,930,131,976 | [Two leaves and the large star](FifthStar.md) share a parent in one arm. The other two are elongated stars. |
| 844,424,930,131,977 | 844,424,930,131,977 | A [three-vertex fork or path](FivePair.md) sits beside the large star. The other two arms are elongated stars. |
| 844,424,930,131,978 | 844,424,930,131,978 | A four-vertex path follows the fork, or a four-vertex star follows the path. The other two arms stay the same. |
| 844,424,930,131,979 | 844,424,930,131,979 | [Two stars each have two lengthened leaves](InsideOpening.md). Beside the large star sits a three-vertex path after the four-vertex path, or a three-vertex fork after the four-vertex star. |
| 844,424,930,131,980 | 844,424,930,131,980 | [One double elongation stays](AfterSpike.md). On the other star, one original leaf now has three children. |
| 844,424,930,131,981 | 844,424,930,131,981 | [Both stars now have the same shape](Delay.md). Each has one branch ending in three tips. |
| 844,424,930,131,982 | 844,424,930,131,982 | The double elongation returns. Its partner has 281,474,976,710,660 vertices and avoids both preceding shapes. |
| 844,424,930,131,983 | 844,424,930,131,983 | [The same partner returns](Sector.md). Its companion has one branch ending in three tips. |
| 844,424,930,131,984 | 844,424,930,131,984 | The double elongation returns with a larger partner. The previous partner cannot embed in this one. |
| 844,424,930,131,985 | 844,424,930,131,985 | [Two copies of the partner from turn 844,424,930,131,982](TreeThree/SectorSeventh.lean) occur together. |
| 844,424,930,131,986 | 844,424,930,131,986 | [The partner from turn 844,424,930,131,984 grows by one vertex](Terminal.md). The new tree must still exclude the partner from turn 844,424,930,131,982. |

[Five-page research note](paper/weak-tree.pdf) · [Detailed proof guide](WeakOpening.md) · [Lean proof of the transition](TreeThree/WeakBlock.lean) · [Reproduce the verification](#reproduce-the-verification)

> **Research in progress.** OpenAI Codex agents developed the new arguments, Lean code and write-up. The formal proofs pass the [recorded checks](verification.txt). [Prior work and possible reviewers](PRIOR_ART.md) records overlaps and open questions. These comparisons concern specific bounds. Independent human review is pending. We make no claim of priority or a world record.

[One count for the suffix](Counting.md) · [Recovering two moves](Second.md) · [Uppercase bounds](NestBound.md) · [Combined Lean theorem](comparison/NestClock.lean) · [Turn twelve](Twelve.md) · [The one-colour block](Eleven.md) · [Research index and failed approaches](RESEARCH.md) · [Reproduce the checks](#reproduce-the-verification)

## What does a longest game look like?

Read either row from left to right. **The only choice through turn twelve comes on turn four.** Choose the fork or the path. On turn nine put two copies of the pattern you passed up under a new green root. On turn ten use one copy and add five green leaves. On turn eleven keep that copy and add two green paths of size two and two green leaves.

![Both optimal openings through turn twelve. Each ends with the pattern skipped on turn four beside a three-leaf star and three single leaves.](paper/twelve.svg)

**What happens on turn twelve?** Keep the green root, the pattern you passed up and three green leaves. That uses eight vertices. [The remaining four vertices must form a green star](Twelve.md), with three leaves under a single parent. Every other start would cap the one-colour game at just 196,604 moves. On the next turn that tree gets an allowance of five, then six, and so on. This continues for exactly the length of a longest one-colour game starting with four vertices. Mathematicians call that smaller number lowercase **tree(3)**.

[Eleven.optimal](TreeThree/ElevenFinal.lean) proves this for **every** longest play. [Twelve.optimal](TreeThree/Twelve.lean) fixes the first tree in the block. The [last tree in it](TreeThree/WeakBlock.lean) has the fixed eight vertices and one leaf. This nine-vertex tree fits every member of the block, so it can appear only at the end. A longest block must include it because it could otherwise be appended. The [next game](Eleven.md#what-remains-to-evaluate) uses unordered triples of green trees, starting with 844,424,930,131,967 vertices to share between them. Its length is still unknown.

**What happens next?** Every longest game has [six consecutive blocks](Fusion.md#six-compulsory-blocks). They end with **14, 13, 11, 12, 10 and 8 vertices** in that order. These numbers count vertices in the last tree of each block. We still need the lengths of the blocks to say when those trees occur. [TrioMore.sizes](TreeThree/TrioMoreFinal.lean) proves the six sizes, refining the [earlier three groups](Trio.md).

**What does the division buy us?** Start with [three stars](StarOpening.md), then [three elongated stars](Elongated.md). From then until the end of the first game, one arm must contain the larger star and the other two must each contain an elongated star. [The first move](ThirdStar.md) of this game uses a star one vertex larger still. [The next](FourthStar.md) puts two unary parents above the original larger star. [One turn later](FifthStar.md) two leaves sit beside that star. The [last move](TreeThree/MarkedLength.lean) uses the larger original star. Each has two elongated stars alongside it. Only the number of turns taken affects the next game's allowance. The exact length of the whole block is two plus the two game lengths. [Two more divisions](MiddlePairs.md) are now verified. First the plain star becomes fixed. Next one elongated star also becomes fixed. Only a single tree varies for the rest of this stage. We still need the optimal lengths. [Five successive pair games](FivePair.md) now suffice for the entire first game.

**How do the five lengths fit together?** After five individual moves the large arm stays fixed through each of five stretches of play. It loses one vertex between stretches. The two patterns on turns 844,424,930,131,977 and 844,424,930,131,978 both occur in longest plays of the triple game. Both leave exactly the same allowances for the two moving arms.

Let $a(r)$ be the longest play of the two middle trees with $r$ spare vertices. Start at $r=2$ and replace $r$ by $r+1+a(r)$ five times. [The resulting number minus two](TreeThree/FivePairProduct.lean) is the length of the first game after the initial two triples. We still need $a(2)$, its later values and the length of the second game.

**Where does the pair rule start working?** [Two spare vertices suffice](PairThreshold.md). Once both remaining trees can exceed their minimum at the same time, every longest play finishes all such pairs first. With only one spare vertex, every longest play breaks this order. The first pair calculation in the five-row formula starts exactly at this threshold.

**Which pair wins the first move?** Each tree has 281,474,976,710,657 vertices. Four shapes give ten unordered pairs. [Every longest play uses all ten](StrictSeeds.md), but [only one can come first](InsideOpening.md). Lengthen two different leaves of a star by one edge each and take two copies. Against any of the other nine openings, Lean constructs a longer play by encoding every remaining move of the strict segment four times. After this forced pair, at least one tree in every remaining pair must avoid the double elongation. The length of that continuation is open.

**What comes second?** Keep one double elongation. On the other star choose a single leaf and give it three children. [Lean proves this pair is compulsory](AfterSpike.md). Once the shorter tree is fixed, eight partners fit the budget. For each of the seven rivals, we can build a longer play that reuses the rival’s entire continuation. [The exact remaining game](AfterSpike.md#the-exact-residual) starts with 562,949,953,421,316 vertices to share between the two trees. Its length is unknown.

**What forces the third pair?** A family of small trees must wait at least $2^{844424930131966998}$ moves from the restart after the second pair. That leaves only one pair that fits immediately. [The proof](Delay.md) keeps the entire continuation while comparing alternatives. The fourth pair still has 46 locally possible partners in a separate finite count. We do not yet know which can occur in a longest play.

**How does the split help?** The next three pairs introduce two trees, $A$ and $T$. [The seventh pair must be $(A,A)$](Sector.md). The remaining length calculation after pair six can compare two successive games for each choice of $A,T$. The first game supplies the starting allowance of the second. A [finite count](tools/sector.py) gives 13,474 compatible choices. [Lean proves the length formula](TreeThree/SectorLength.lean). Which choices maximize the sum remains open.

**What becomes simpler?** [The eighth pair](Terminal.md) uses an extension of $T$. Much later, $T$ itself returns. From then until the first game ends, every pair has a copy of $T$. The other tree plays a longest sequence on its own. If there are $p$ pairs between the seventh pair and the return of $T$, that single-tree game starts with an allowance of $2^{48}+3+p$ vertices. [Lean proves the resulting length formula](TreeThree/TerminalLength.lean).

**What must appear in all five rows?** Call a tree middle if it contains the elongated star $Y$ but misses the plain star $E$ of the same size $b=2^{48}$. Take any middle tree on at most $b+5+2^{1000(3b-1)}$ vertices. [Lean proves](TreeThree/InsideFiveBridge.lean) it must occur beside $Y$ with each of the five successive fixed trees in every longest TREE(3) play. [A counting formula](InsideFive.md) gives the number of these compulsory terms. The complete set of larger trees is still unknown.

**In what order?** During the single-tree part of each row, look at the variable tree. At every vertex with $d=2^{48}-2$ children, count how many of those children have children of their own. Take the largest count. [Lean forces](TreeThree/FanRows.lean) all the trees scoring $d$ first, then those scoring $d-1$, and so on down to one. Each level is [separately longest at the allowance it reaches](FanCut.md). The five segments together have $1,407,374,883,553,270$ such blocks. Their lengths remain unknown.

**When can we eliminate the third tree?** [The one-cover theorem](OneCover.md) shows where the first extra vertex goes when the upper tree has a small minimum. If every one-vertex extension embeds in all larger upper trees, the first move settles the entire upper choice. In a chain with two spare vertices and the stated closure, the length is $1+a(2)+a(3+a(2))$, where $a(r)$ is the optimum for two middle trees with $r$ spare vertices. [All five rows](FivePair.md) now follow from the small cases. Computing the function remains open.

**How much of the next block is solved?** Given the right opening moves, [one count and a yes/no test](Counting.md) now give the entire remaining length by roughly a third of the way through that block. Previously we still had to optimize over one growing branch at that point. In a [small example](Counting.md#a-small-example), 17 surviving shapes below the allowance give exactly 21 more moves. The count at the actual scale is still unknown. A [paper argument](Rays.md) would move the guaranteed counting point to roughly one eighth of the block.

**What do we know about the first three triples?** [All three use every available vertex](TreeThree/SecondThird.lean). Suppose we change the rules so that after the first increase the size limit stays fixed. Then the longest game uses [every eligible shape except six](TreeThree/OpeningSixCap.lean). In the real game the limit keeps increasing. In [two small tests](Lookahead.md), the best opening when the limit rose twice lost when it rose three times. This is why counting only the next few turns can mislead us.

**Which triples must appear?** Let $t=844424930131967$ count the vertices shared by the three arms on the first turn of this block. At total size $t+1$ every eligible triple occurs except the six obtained by extending the three-star opening. [Lean verifies this in the original growing game](TreeThree/StarOpening.lean). In the first $t$ moves of the block [every arm must contain the smaller star](TreeThree/StarHigh.lean). Any triple with at least one binary arm, where each vertex has at most two children, is [compulsory through a much larger range](OneArm.md).

**Why these stars?** The [first exchange](Balance.md) leaves only two spare vertices after accounting for one large star in each arm. The [second exchange](Balance.md#splitting-the-two-spare-vertices) shows the two vertices go to different arms. The [third](StarOpening.md#three-types-of-later-moves) shows they must each become a new leaf at the centre of a star. In each exchange, an alternative opening would let us construct a longer game. The [initial calculation](AfterStars.md) left 57 candidates for the second triple.

**What can happen next?** [Two exchanges](Thirteen.md) cut the 57 candidates down to thirteen. Then Lean excludes [two mixed shapes](SecondStar.md), [four shapes involving the larger star](SecondUpper.md) and [three identical unary extensions](CubeDelay.md). Of the six left, [two more exchanges](TwoRows.md) rule out four. The smaller star from the first triple cannot return as a whole arm [in the rest of the first $2^{999t}$ moves](TreeThree/SlotMinimum.lean) of the block.

**What rules out the last alternative?** Suppose one arm of the second triple were a plain star. That would severely restrict the third triple. Using both moves as constraints on the rest of the game, [we can construct a longer play](Elongated.md#why-the-mixed-second-row-loses). This forces three elongated stars. [All three test triples occur](TreeThree/JointSecond.lean), including two elongated stars together with a star two vertices larger than the original small star. A [separate finite count](TwoRows.md#what-the-remaining-question-controls) gives 35 omissions at size $t+2$. [Lean first restricts the third triple to two shapes](TreeThree/JointThird.lean).

**Why is the third triple fixed?** The other choice would let us [play two copies of every move in a long initial segment](ThirdStar.md). The extra turns pay for changing all later moves. That contradicts maximality. [Lean now determines membership](TreeThree/DoubleStarLayer.lean) through size $t+3$. A [finite calculation](ThirdStar.md#what-happens-at-the-next-three-sizes) counts 211 omissions through this size. When the limit freezes there, a different opening gives only 199 omissions. This comparison needs no optimality claim for either capped witness.

**Why do the two openings tie?** In a longest game the trees containing the unused pattern come first after turn nine. Within that part we can exchange the two patterns without changing how many trees fit. The next part is identical for both openings. [Both rows attain the maximum](TreeThree/TwinFinal.lean).

**There are exactly two ways to play the last $3(N+1)/4$ turns**, counting tree shapes for a fixed final colour, where $N=\mathrm{TREE}(3)$. [The count is verified in Lean](TwoCoordinates.md). On turn $(N-1)/2$ the tree is a root with two leaves. The last $(N+1)/2$ trees are paths of the same colour. They start at $(N+1)/2$ vertices and lose exactly one vertex each turn, ending with a singleton. [Why the ending is forced](Phases.md).

## How much did the uppercase bounds improve?

**How big is one application of $J$?** Start with a rule that adds one. At each new level, take an input $n$ and apply the previous rule $n$ times, starting at $n$. Level one doubles the input. Level two doubles it $n$ times. At level three, starting from just 3, the first two steps already give 24 and 402,653,184, with one step still to go.

Now let the input choose the level. This gives $F_\omega(n)=F_n(n)$. Count that as the first block. The [previous rule](Refinement.md#a-nested-clock) let the input choose how many such blocks to use. The [new rule](Fresh.md#a-clock-with-four-children) lets the input choose how many **groups** of blocks to use. Each time a new group starts, the current number sets its block count. In symbols, $J(n)=F_{\omega^3}(n)=F_{\omega^2 n}(n)$.

**How much did the lower bound increase?** Start at the [previous lower bound](GraftVectors.md). Apply the [endgame formula](TreeThree/Bracket.lean) once for every unit of the [new reserve](NestBound.md#why-the-global-lower-bound-moves), feeding the result back each time. Even that falls short of the new lower bound. The reserve itself exceeds the result of applying the new nested rule to the previous reserve 140,737,488,355,320 times. [NestClock.separation](comparison/NestClock.lean) gives the precise inequalities.

**How much did the upper bound fall?** Let $S$ be the [endgame formula](TreeThree/Bracket.lean), which converts a particular turn number into a game length. Write $U$ for the new upper bound. Start at $U$ and apply $S$ repeatedly, using $U$ as the number of applications. [ShiftClock.gap](comparison/ShiftClock.lean) proves that the result exceeds $U$ and still fits within the [previous upper bound](comparison/Fresh.lean). We cannot estimate how close either bound is to the answer.

**Why did it fall?** [One calculation](comparison/RapidSeed.lean) shortens the ordinal expression needed to bound the remaining play. [The other](TreeThree/ShiftTax.lean) shows that a proposed length requires more resources than previously proved. [Taking the smaller of the two](Shift.md#why-two-improvements-are-needed) preserves the improvement even after rounding. [The earlier comparison](comparison/Iteration.lean) gives the gap to the December family.

**What about other bounds?** [Phyrion1343's December interval](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/Linear.lean) uses different growth rules. [Comparing the rules at smaller indices](Normalize.md) reveals two changes in which rule gives larger numbers. A [separate result of Yusuke Hayashi](https://github.com/yhay81/tree-hardy/blob/f7196c8964f3980b72135ae5d70ec19c3d723e2c/TreeHardy.lean#L86-L92) gives an interval in a Hardy hierarchy. [Hayashi’s displayed lower endpoint is 2](PRIOR_ART.md#hayashi-and-the-treebounds-hierarchy) at three colours. The upper comparison with Hayashi and the full comparison with Phyrion1343 remain open. We verified [Phyrion1343's weak-tree premise](address/Bridge.lean) separately with only the three standard Lean axioms. [Source comparison and possible reviewers](PRIOR_ART.md#other-formalizations)

The [three earlier ranked guarantees](Ranks.md) already exceed the one in the [six-page paper](paper/spines.pdf). That paper compares the older proof to [Deedlit’s 2013 expression](https://math.stackexchange.com/a/320162) and [our two-depth bound](Goucher.md). Priority relative to other work remains unresolved.

## How the construction works

Suppose the first vertex is red. Any later red vertex would contain the first tree. That leaves green and blue. Each turn allows another vertex, but every earlier tree rules out some choices.

![In the two-depth construction, moving the blue squares closer to the root prevents an earlier tree from fitting inside a larger one.](paper/marker-depths.svg)

The [earlier construction](paper/markers.pdf) moved blue vertices closer to the root. A path can stretch in an embedding, but it cannot shrink. That lets the larger tree on the right avoid the smaller one.

The [spine construction](Spines.md) puts counters along a path. Removing a blue leaf at the top lets lower levels start over. The [ranked construction](Ranks.md) gives each level two counters. One counts leaves and the other counts longer branches. Lowering the second lets an entire group of levels start over with a larger budget. The [guard construction](Guard.md) adds branches whose heights allow many independent restarts. The [fan construction](FanGuard.md) varies the number of blue leaves at their ends. Reducing that number permits the whole earlier process to restart. The [spare-branch proof](SafeBoost.md) runs an entire smaller game inside a spare branch. Every move there earns one more vertex of initial allowance when the next stage starts.

The [nested construction](Hyper.md) lets one of these smaller games run further games of its own. A branching pattern reserved by the outer game stays absent from the inner ones. Lean proves that this works at every depth up to the starting length supplied by the earlier construction.

The [previous proof](Pure.md) fits a whole one-colour game into a side branch before those nested games start. Just three of the extra turns already pay for four more applications of the deepest rule. The first covers the old lower bound. The other three give the comparison with the nested construction.

The [path construction](Repeated.md#how-the-longer-play-fits) uses a series of shorter and shorter green paths beside a free branch. Shortening the paths lets us start another game in that branch. At each restart we can spend the extra turns already earned. In the [upper-bound proof](Repeated.md#the-upper-calculation) we instead fit extra moves into an auxiliary game with a known ceiling. That leaves less room for the original game.

The [nested construction with three branches](Trio.md#a-longer-play) replaces each path by a copy of an entire tree. A fork near the top lets the game on one branch restart many times before the other two need to change.

In the formal game, children are unordered, the root may move, and embeddings preserve colours, distinct vertices and lowest common ancestors. See [Friedman’s definition](https://fomarchive.ugent.be/2006-March/010279.html) and the [Lean model](src/FriedmanOrderBridge.lean).

## Continuing the work

The [research index](RESEARCH.md) lists each approach, result, evidence and next test. The [log](PROGRESS.md) records milestones in order. [Lean rules out 13 of the 15 four-vertex choices on turn four](TreeThree/DTwo.lean) in the restricted colour game. Yet [all 15 must be played](TreeThree/MustPlay.lean) before the final one-colour phase. [Every full optimum](TreeThree/Forced.lean) attains that restricted maximum before turning permanently green. After turn 4, [a long stretch of moves must contain the other candidate as a pattern](Fifth.md). Switching those candidates can change an embedding in either direction. [Two small examples](Seven.md#why-exchanging-the-two-patterns-fails) show why. [The next reduction](Eleven.md#what-remains-to-evaluate) separates the one-colour block from a game of triples. The remaining maxima still need to be evaluated.

**You’re welcome to fork this repository, check the arguments and publish your own findings.** Please maintain follow-up work in your own fork. There’s no need to contact the repository owner or wait for a pull request to be merged.

| Question | Where to start |
| --- | --- |
| Do the definitions match the game? | Compare [the embedding relation](src/proofs/Basic.lean) and [the order model](src/FriedmanOrderBridge.lean) with Friedman’s formulation. Check root movement and the first turn. |
| Does the written argument match Lean? | Compare [the upper bound](Shift.md) with [ShiftTax](TreeThree/ShiftTax.lean) and [RapidSeed](comparison/RapidSeed.lean). Compare [the lower bound](NestBound.md) with [NestPlay](TreeThree/NestPlay.lean), [NestWidth](TreeThree/NestWidth.lean) and [NestClock](comparison/NestClock.lean). Compare the [earlier guide](Fresh.md) with [Cube](comparison/CubeBuild.lean), [GuardWidth](TreeThree/GuardWidth.lean), [TrimSeed](comparison/TrimSeed.lean), [TaxLeap](TreeThree/TaxLeapFinal.lean) and [Fresh](comparison/Fresh.lean). |
| Is this construction already known? | Check the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3) and related work. State the embedding convention and the size limit on turn one when comparing formulas. |

If you build on this work, identify the commit you checked, credit the original sources and describe any changes. For a paper, verify the mathematics and references independently and disclose the role of AI. Use [The tree-3 project](CITATION.cff) for the software citation. The repository owner initiated the project and makes no claim of mathematical authorship.

<details>
<summary>Historical formulas and comparisons for earlier constructions</summary>

Write $w(x)$ for the longest **one-colour** game with a budget of $x+i$ vertices on move $i$. This is the weak tree function in [Goucher's definition](https://cp4space.hatsya.com/2012/12/19/fast-growing-2/). Write $g^{[m]}$ for applying $g$ exactly $m$ times and put $f(m)=w^{[m]}(7)$.

For the spine result preceding the [ranked improvements](Ranks.md), define

$$
D_0(x)=w(x),\qquad D_{d+1}(x)=D_d^{[x]}(x),\qquad H(x)=D_x(x).
$$

$$
N=\lfloor f(6)/6\rfloor,\qquad L=H^{[N+2]}(N),\qquad C=7+f(6)+4L.
$$

[Spine.comparison](TreeThree/SpineBound.lean) proves

$$
\boxed{D_2(D_1(w(8)))<H(N)\le L<C+w(C)\le\mathrm{TREE}(3).}
$$

The leftmost expression is from [Deedlit's 2013 answer](https://math.stackexchange.com/a/320162) in the stated convention. The very first diagonal step $H(N)$ also strictly exceeds the full bound in our [v0.1.0 preview](https://github.com/donutdan4114/tree-3/releases/tag/v0.1.0). See the [illustrated proof](paper/spines.pdf) and [Lean guide](Spines.md). We have not established an ordering with the other estimates in the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3).

**Earlier two-depth construction**

$$
f(m)=w^{[m]}(7), \qquad R=f(f(9)+10), \qquad S=f^{[R+3]}(8).
$$

[Goucher's Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) gives the leftmost benchmark. Combining [Goucher.comparison](TreeThree/Goucher.lean) with [Surplus.comparison](TreeThree/Surplus.lean) gives

$$
\boxed{f^{[5]}(8) < S < S+20+w(S+20) \le \mathrm{TREE}(3).}
$$

The [illustrated note](paper/markers.pdf) proves the inequality in three pages. The [proof guide](Goucher.md) includes the opening moves, turn budgets and corresponding Lean declarations. The bound uses a one-colour maximum. A [separate arithmetic lower bound](LowerDesign.md) uses only explicit recursions. We have not established an ordering between those two project bounds.

The [contribution to the Googology register](https://github.com/yhay81/googology/pull/42) targets **Goucher's original fivefold inequality** in that library's own model. The accompanying draft contains the subsequent comparisons.

</details>

## Reproduce the verification

Use Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan). The repository pins [Lean 4.19.0](lean-toolchain) and [Mathlib](lake-manifest.json). Run these commands from the root of the checkout or extracted source archive.

```sh
. ./env.sh
lake exe cache get
lake build TreeThree.WeakBlock
lake env lean CheckWeak.lean
```

The focused check prints the definitions, `exactWeakThree` and `adjacentSizes` with their axiom dependencies. Its list indices start at zero. To repeat the full project verification, including this focused check, run

```sh
./verify.sh
```

The [recorded run](verification.txt) reports `Passed 3696 axiom checks.` and `Opening counts match through size 7.` The [driver](verify.sh) builds the Lean extension, runs [Check.lean](Check.lean) and checks the axioms of 3,696 distinct declarations, followed by the two statements in [CheckWeak.lean](CheckWeak.lean). The driver also checks for an explicit report when Lean uses no axioms. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. An [independent Python enumeration](check_opening.py) checks small opening cases. The [spine test](check_spine.py) also checks 97,344 ordered pairs of small trees and 7,488 fork exclusions. The [ranked test](check_band.py) checks 179,776 ordered pairs with 36,799 embeddings.

**For the December comparison**, run `./comparison/verify.sh` after the main build. This downloads a pinned [third-party source archive](https://tree3-bounds.ryansim92.chatgpt.site/review/) and builds it in a temporary directory. [Instructions and checksum](Comparison.md#reproduction) · [194 additional checks](comparison/verification.txt)

**For the independent weak premise**, run `./address/verify.sh`. It checks a pinned copy of [Phi/WeakSpec.lean](https://github.com/Phyrion1343/TREE3-Lean/blob/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/WeakSpec.lean) and builds [the translation](address/Bridge.lean). You can pass the path of a local copy as the first argument. [Verification transcript](address/verification.txt)

The [research index](RESEARCH.md) also links exploratory tests. Run them and check local links with `python3 -B tools/check_research.py` using Python 3.10 or newer. Their results are separate from the Lean proof.

A successful build verifies the formal statements under the definitions in the code. It cannot tell us whether those definitions capture the intended game or whether an earlier paper already proved the result.

<details>
<summary>Focused checks, smaller cache download and proof size</summary>

For a smaller download, replace the cache command above with these two commands.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Combinatorics.SetFamily.KruskalKatona Mathlib.Data.Finset.Sort \
  Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Prime.Defs Mathlib.Data.Nat.Sqrt \
  Mathlib.Data.List.NodupEquivFin \
  Mathlib.Algebra.BigOperators.Group.List.Basic
```

These commands measure the proofs of the interval, opening results, earlier bounds and shared dependencies.

```sh
mkdir -p work
lake build TreeThree.StarFinal TreeThree.OneArm TreeThree.NestWidth TreeThree.TerminalLength TreeThree.TerminalBridge TreeThree.SectorLength TreeThree.SectorBridge TreeThree.DelayBridge TreeThree.AfterSpikeBridge TreeThree.AfterSpikeRemaining TreeThree.FourthFan TreeThree.SecondThird TreeThree.OpeningSixCap \
  TreeThree.TrioNextAdaptive TreeThree.ScoreRun TreeThree.GuardWidth \
  TreeThree.TaxLeapFinal TreeThree.TagPeakFirst TreeThree.TagExactFinal TreeThree.HyperSpread
lake env lean -s 65536 tools/Measure.lean > work/deps.log
head -n 24 work/deps.log
python3 tools/measure.py
```

The main project extension has 126,124 lines in 1,073 Lean files, with 8,336 explicit theorems or lemmas by a line-based count. The 25 files on opening recovery and capped play account for 3,021 lines and 154 theorems or lemmas. The 316 files on the three-star opening add 32,483 lines and 1,798 theorems or lemmas. The three files on binary triples and local extensions add 676 lines. The 21 modules on guarded plays and 14 on local upper bounds account for 4,862 lines. The [measurement report](tools/counts.txt) separates the core source, imported libraries and verification drivers. The 39 files for lowercase three and its transition account for 4,470 lines and use earlier shared results. The [external comparison](comparison) adds 6,943 lines in 35 separately checked files. The address translation adds 67 lines. Line counts include comments and blank lines.

</details>

## Other results and open questions

The [results guide](Results.md) covers upper bounds, the remaining optimization problem and what can be proved about the final digits. [PROGRESS.md](PROGRESS.md) distinguishes checked results from proposals.

<details>
<summary>Exact reductions, proof files and unverified ideas</summary>

**What would finish the exact calculation?**

Start on turn 2. Allow every tree containing blue. Allow a green-only tree if it contains either a vertex with at least three children or a vertex with two children that both have descendants. Call the maximum number of moves in this restricted game $P$.

1. [Front.reduction](TreeThree/Front.lean) identifies the next turn as $u=2+P$.
2. [Optimum.exactComb](TreeThree/Optimum.lean) evaluates the next stage for every $u\ge4096$. It processes the remaining combs with at least three forks in descending order of fork count. The [Ackermann recurrence](Results.md#what-can-now-be-evaluated) gives the resulting turn $h$.
3. [Barstein's tower identity](https://hexagonmath.org/pdf/2612.03285v1#page=18) gives $\mathrm{TREE}(3)=4b_{h-3}-1$, where $b_0=2$ and $b_{j+1}=2^{b_j}$.

**Evaluating $P$ is the unresolved step.** A [terminating search](TreeThree/Search.lean) and a [finite product identity](Product.md) encode this kind of optimization. Their computational cost still prevents an evaluation at the required scale.

**Other results**

| Question | Lean declarations and notes |
| --- | --- |
| Can nonbinary one-colour trees be played before binary noncombs? | [BinarySplit.exchange](TreeThree/BinarySplit.lean) for starts at least $2^{999}$ · [proof outline](Noncomb.md) |
| How many opening pairs need consideration? | [Forced.three](TreeThree/Forced.lean) forces one pair on turns 2 and 3 and leaves two possible shapes on turn 4. |
| Can a fixed family of moves be put in legal order? | [Profile.schedule](TreeThree/Profile.lean), [Profile.insert](TreeThree/Insertion.lean) and [ProfileTrees.transition](TreeThree/Transition.lean) |
| How long can the tuple and sorted-pair games last? | [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) and [Sorted.pairLower and pairUpper](TreeThree/SortedPairs.lean) |
| Are there explicit upper bounds? | [TaxLeap.Diagonal.arithmetic](TreeThree/TaxLeapFinal.lean) uses [two inverse calculations](Fresh.md#two-smaller-estimates-from-the-local-games) to improve the ceiling. |
| What can we say about the digits? | [Agreement.threeFour](TreeThree/Agreement.lean) and [Agreement.hundredCommon](TreeThree/Hundred.lean) concern the **number of matching trailing digits** of TREE(3) and TREE(4) |

[OpeningFour.split](TreeThree/OpeningFour.lean) reduces the comparison of D with E to 14 cases after E. [OpeningOne.gap](TreeThree/OpeningOne.lean) proves D wins that comparison in the colour game. The [two-colour upper calculation](Joint.md#one-branch-after-the-optimal-opening) now uses just one of 27 entries, counted with repeats. The [spare-turn proof](ExtraCap.md) gives a strict reduction compared with the later four-label estimate.

**Recovering the first two moves.** [Lean proves](TreeThree/SecondMin.lean) that knowing the shapes used at cost $t+2$ in a longest play of Pair or Three determines its [first two shapes in order](Second.md). At the actual Three start, [at most ten membership tests](Probes.md) suffice for one proposed first move. A [paper argument with finite checks](ThreeTests.md) reduces that number to three. The [three-star theorem](StarOpening.md) now settles the first move independently. The layer at $t+2$ remains to be determined. A [separate draft](Fourth.md) argues that the fourth move also uses the full allowance and that the shapes played at that cost determine the first three moves. Lean verifies the [local extension lemma](TreeThree/FourthFan.lean). The exchanges remain open.

**What changes when the size stops growing?** Lean gives [a formula after two increases](TreeThree/SecondCap.lean) in terms of two counts. The [draft count](Shadow.md) predicts 40 total omissions at the actual start under that cap. A [further draft](Lookahead.md) predicts 199 after three increases and a different winning opening. An [independent calculation](tools/compressed.py) checks the reduced boundary cases directly at the actual start. The general counts and a [related obstacle to compression](Macaulay.md) still need formal verification. To reproduce the finite checks separately, run `python3 -B tools/shadow.py`, `python3 -B tools/cross.py` and `python3 -B tools/lookahead.py`.

The proposed [sorted triples](SortedPair.md), [alternative interleaving proof](SortedPairGap.md), [further profile arguments](ProfileResearch.md) and [branching counterexample](BranchSplit.md) require review. See the [research log](PROGRESS.md) for the boundary between verified results and conjectural extensions.

</details>

## Sources and attribution

The 169 Lean files in [src](src) are unchanged from Geir Barstein's [The Arithmetic Structure of Friedman's TREE Function](https://hexagonmath.org/2612.03285v1), software edition 1.0.0-rc1. See the [upstream citation](upstream/CITATION.cff), [Apache 2.0 license](LICENSE) and [dependency notices](upstream/RIGHTS.md). This project adds [TreeThree](TreeThree), the [aggregate module](TreeThree.lean), verification tools and notes.

The separate [comparison](Comparison.md) extends the [20 December TreeBounds release](https://tree3-bounds.ryansim92.chatgpt.site/review/) credited to ChatGPT prompted by Ryan Simonelli. That work already gives a related opening and an ordinal simulation. See the [review of prior work](PRIOR_ART.md) for precise overlaps.

Further reading includes [Giroux on weak trees](https://arxiv.org/pdf/2601.19658#page=2), [León Sánchez and Ovchinnikov on tuples](https://arxiv.org/pdf/1508.07508#page=3) and their [corrigendum](https://arxiv.org/pdf/1710.07632#page=1), and the [MathOverflow discussion](https://mathoverflow.net/questions/93828/how-large-is-tree3).

The [upstream archive](https://tree-arithmetic-barstein.barstein.chatgpt.site/) identifies its source snapshot as `9ee5e48e06eb868be19577b70ce8b858c5b86f43`. The SHA-256 of the downloaded `TREE-Lean.zip` is `98c4356f588fc19410d8c2b7b73f00662cb8d592b4a86d3055f067ecbd73a8b1`.

[Lowercase note source](paper/weak-tree.tex) · [Spine manuscript source](paper/spines.tex) · [Diagram generator](paper/draw_spines.py) · [Earlier note](paper/markers.tex) · [Proof measurements](tools/counts.txt) · [Software citation](CITATION.cff)
