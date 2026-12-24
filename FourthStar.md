# The fourth triple is forced

**24 December 2026 UTC.** Every longest uppercase TREE(3) sequence uses all **844,424,930,131,975** available vertices on that turn. Its three large arms are two elongated stars and a plain star with two successive unary parents. The fixed four-vertex branch and the root account for the other five vertices. [UpperSteps.uppercase](TreeThree/UpperStepsBridge.lean) verifies the four consecutive turns in one colour frame. The proof also identifies [the exact game left in this part](TreeThree/UpperStepsFourth.lean).

Let $b=2^{48}$, $t=3b-1$. Use the conventions of [the third triple](ThirdStar.md). The plain stars $A,E,Z$ have $b-1,b,b+1$ vertices respectively. Extend one leaf of $A$ by an edge to get $Y$ of size $b$. Write $U$ for adding a unary parent, $\ell$ for a tip, $P_2$ for a rooted edge and brackets for a new root with the listed children. Embeddings are injective, preserve meets, may move the root and may permute siblings. An earlier move may not enter any later move. The **total** allowance increases by one each turn.

| Uppercase turn | Three large arms | Total size of these arms |
| ---: | --- | ---: |
| 844424930131972 | $A,E,E$ | $t$ |
| 844424930131973 | $Y,Y,Y$ | $t+1$ |
| 844424930131974 | $Z,Y,Y$ | $t+2$ |
| 844424930131975 | $U^2E,Y,Y$ | $t+3$ |

## Two possibilities

The [earlier cut](MiddlePairs.md) gives an independently optimal part starting with $Z,Y,Y$. Its upper tree receives $E$, strictly exceeds it in size and misses $Y$. Each of the two unordered middle trees receives $Y$ and misses $E$. Comparisons necessarily match upper to upper.

After $Z,Y,Y$ every surviving upper misses $Z$. It must contain $UE$. Otherwise it could only be a plain star, which by its size would receive $Z$. Thus [the new minimum](TreeThree/UpperStepsBase.lean) costs $b+1$. At $t+3$ there is one spare vertex. [The one-cover rule](OneCover.md) forces it into the upper arm and the middle pair is $Y,Y$.

If some branching ancestor sits over an occurrence of $E$, then $[E,\ell]$ enters. Otherwise [the root is unary](TreeThree/UpperStepsChoice.lean), and removing it gives a tree still strictly larger than $E$ and receiving $E$. That tree contains $UE$ by the same star argument. Equal-size comparison therefore leaves just $[E,\ell]$ and $U^2E$.

## Why branching loses a turn

Suppose $[E,\ell]$ is chosen. Every surviving upper is then a unary chain over $E$. [The chain proof](TreeThree/UpperStepsThin.lean) verifies closure and ordering by size. From $t+4$ there are two spare vertices over $UE,Y,Y$. [The two-row theorem](TreeThree/OneCoverTwo.lean) forces the old order in the table. A row holds the upper tree fixed while the middle pair varies. The first terms in each column all use $Y,Y$.

| | Proposed play | Longer play |
| --- | --- | --- |
| Initial uppers | $[E,\ell]$, $U^3E$ | $U^2E$, $[E,\ell,\ell]$, $[E,P_2]$ |
| First complete row | $U^2E$ | $[E,\ell]$ |
| Second complete row | $UE$ | $UE$ |

[The new first three terms](TreeThree/UpperStepsSmall.lean) cost $3b+2,3b+3,3b+3$. The third leaves one vertex unused, which the rules permit. The first requires $E$ at depth at least two. All later uppers have it only at depth one. The second cannot enter the third because it has three root children, and a dive fails by size. Both are larger than the remaining uppers.

[Transfer both rows](TreeThree/UpperStepsLong.lean) without changing any middle pair. Their upper sizes and comparison rules stay unchanged. Each moved pair has one extra unit of total allowance. This is a legal play one move longer, contradicting optimality. It proves [UpperSteps.fourth](TreeThree/UpperStepsFourth.lean).

## Remaining length

[UpperSteps.stages](TreeThree/UpperStepsFourth.lean) gives three independently optimal parts after these first four moves. The first starts at $t+4$. Its uppers receive $UE$ and miss $Y,Z,U^2E$. This constrains every occurrence of $E$ to depth one. If this part has length $q$, the next keeps the upper fixed at $E$ with pair allowance $2b+3+q$. Its length is $a(3+q)$ in the notation of [OneCover](OneCover.md). Then comes the [unmarked remainder](MarkedBlock.md) with the accumulated allowance. In particular the length of the original Three game is

$$
  4 + q + a(3+q) + \text{length of the unmarked remainder}.
$$

The substitution follows from the stage lengths. These lengths are still unknown. [The next step](FifthStar.md) resolves the opening of the first part and extracts two more fixed rows. [The five-row proposal](FiveUpper.md) would go further by eliminating $q$. No change to either global estimate follows here.

[Independent review and earlier comparisons](PRIOR_ART.md#the-fourth-triple) · [Reproduce the full verification](README.md#reproduce-the-verification)

The [finite test](tools/fourth_star.py) counts leaf multiplicities without expanding them. It checks the sizes, exclusions and comparison tables before and after the exchange for seven values of $b$, including the actual value. Each pool has fifteen unordered pairs from five middle shapes and two rows, giving 900 ordered comparisons per value. It does not test arbitrary middle pairs.

    python3 -B tools/fourth_star.py
