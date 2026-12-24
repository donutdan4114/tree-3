# One test for the first pair

**24 December 2026 UTC.** The [five-row formula](FivePair.md) starts with two spare vertices. Lean now isolates exactly ten possible shapes for the first pair under the size and strictness constraints. **Every longest play uses all ten** somewhere. One particular pair with one extra vertex distinguishes an opening with two double elongations from the other nine openings. [The unrestricted comparison](InsideOpening.md) now proves absence in every optimum. Neither global TREE(3) bound changes.

## From four trees to ten pairs

Put $b=2^{48}$ and $d=b-2$. Let $D(T_1,\ldots,T_j)$ have a root with the displayed children and $d-j$ further tips. Write $P_i$ for an end-rooted path of size $i$, $S_i$ for a centred star of size $i$, and $U$ for a unary parent. Use $Y=D(P_2)$ and $E=S_b$. A middle tree receives $Y$ and misses $E$. A strict one has more than $b$ vertices.

Play unordered pairs of middle trees at total allowance $2b+2=562949953421314$, increasing by one per turn. The order is bijective matching by injective meet-preserving embeddings, with unordered children and moving roots. No earlier pair can enter a later one. The Lean statements include a fixed $E$ costing $b$ alongside the pair. Since neither variable can receive $E$, it cancels in comparisons.

[Both trees must be strict at the start](PairThreshold.md). The first pair therefore spends exactly $b+1$ vertices on each tree. Up to shape, these are its options.

| Name | Form | Description |
| --- | --- | --- |
| $B$ | $D(P_2,P_2)$ | Two distinct leaves elongated by one edge each |
| $I$ | $UY$ | A unary parent above $Y$ |
| $L$ | $D(P_3)$ | One path with three vertices below the large root |
| $K$ | $D(S_3)$ | One three-vertex fork below the large root |

Here $B$ stands for the double elongation, called **spike** in [StrictSeeds](TreeThree/StrictSeeds.lean). The earlier Lean name StarWarm.B denotes the plain star $E$.

[StrictSeeds.oneOf](TreeThree/StrictSeeds.lean) proves that **every** strict tree contains at least one of these four. If $Y$ occurs strictly below the root, the tree takes $I$. Otherwise the root has at least $d$ children, and at most $d$ because the tree misses $E$. Two nonleaf children give $B$. With just one nonleaf child, strictness requires that child to have at least three vertices. It takes either the path or the fork, giving $L$ or $K$. At size $b+1$ the embedding is reversible by equal size.

[StrictSeeds.opening](TreeThree/StrictSeedsStart.lean) applies this classification to every longest play at this input. [StrictSeeds.legal, unique and count](TreeThree/StrictSeedsTen.lean) show there are ten distinct unordered pairs of the four minima, repetitions allowed. These ten all fit. This does not show they can all occur **first** in an optimum.

In fact [StrictSeeds.occurs](TreeThree/StrictSeedsTen.lean) puts each of the ten somewhere in every longest sequence. For an affordable pair missing from the whole sequence, insert it just before the first pair that enters it. It cannot enter a later pair by transitivity, since then the displaced pair would have entered that later pair. If nothing enters it, append it. Either operation gives a longer sequence. This is the [initial affordability principle](TreeThree/Insertion.lean).

## The test

Set $C=D(P_2,P_2,P_2)$ by elongating three distinct leaves. The pair $(B,C)$ costs $2b+3$, so first fits on turn two of this pair game. The following equivalence holds for every longest play.

$$
\text{First pair is }(B,B)
\quad\Longleftrightarrow\quad
(B,C)\text{ occurs nowhere in the play.}
$$

* If $(B,B)$ starts, it enters $(B,C)$. That forbids the test pair at every later turn.
* In the other direction, the only minimum entering $B$ is $B$ itself. [StrictSeeds.onlySpike](TreeThree/StrictSeedsProbe.lean) proves the same for $C$. Its children have size at most two, so no child can take $Y$, $P_3$ or $S_3$. Every different opener therefore leaves $(B,C)$ legal. It fits as soon as the second turn starts. The same insertion argument in the remaining game makes it compulsory.

[StrictSeeds.recognize](TreeThree/StrictSeedsProbe.lean) applies the earlier [TagPeak.first](TreeThree/TagPeakLayer.lean) to the new classification. The test concerns membership anywhere in the sequence. It does not predict that the test pair occurs on turn two.

The implication matters for the **uncapped** game. A calculation freezing the allowance after one increase would restrict the possible continuations. It cannot settle this membership question on its own. [Inside.omitted](TreeThree/InsideFirst.lean) settles the test by comparing unrestricted continuations. We still need the length of the strict continuation and the subsequent single-tree game at the allowance it earns.

## Independent checks

Run the [finite test](tools/strict_seeds.py) from the repository root.

    python3 -B tools/strict_seeds.py

For $b=7,8,9,10$ it checks all unordered rooted trees through size 11 for the four minima and their coverage. It also checks the ten pairs and the test pair directly at $b=12,20,2^{48}$ using compressed leaf counts. The finite cases check comparisons only. See the [source review](PRIOR_ART.md#the-first-pair-at-two-spare-vertices) for prior methods and open questions.
