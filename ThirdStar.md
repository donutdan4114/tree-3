# The third triple is forced

**24 December 2026 UTC.** On turn **844,424,930,131,974** of every longest TREE(3) play, the three large arms consist of a star on $2^{48}+1$ vertices and two elongated stars on $2^{48}$ vertices each. The elongated arms are the same as those on the preceding turn. [DoubleStar.uppercase](TreeThree/DoubleStarBridge.lean) gives the three consecutive turns in one colour frame. A [later separation](MarkedBlock.md) identifies the last move of the game that begins on this turn. Its length remains unknown. [The next triple is also forced](FourthStar.md).

As in [the proof for the second triple](Elongated.md), let $m=2^{48}-1$, $d=m-1$, $t=3m+2=844424930131967$. The arms have at least three vertices each and total size at most $t+i$ at zero-based index $i$. Match the three arms up to permutation by moving-root injective meet-preserving embeddings with unordered siblings. Write $A,E,Z$ for stars on $m,m+1,m+2$ vertices. Extend one leaf of $A$ by an edge to get $Y$. Write $U$ for adding a unary parent, $\ell$ for a leaf, $P_j$ for a path on $j$ vertices and brackets for a new root above the listed children. A low arm misses $A$. An upper arm receives $E$. A marked arm receives $E$ or $Y$.

[The previous theorem](TreeThree/JointThird.lean) gave $AEE$, then $YYY$, then $ZYY$ or $U(E)YY$. The following exchange rules out the last possibility. A saving of just two turns at the start pays for a much more expensive change later.

## Why the upper arm becomes a star

Suppose the third move is $U(E)YY$. In any later fully marked triple there is an upper arm, since otherwise $YYY$ enters. There is only one, since otherwise $AEE$ enters. The other two arms receive $Y$. The upper arm $W$ must therefore miss $Y$ and $U(E)$.

If any proper subtree of $W$ received $E$, a parent above it would give $U(E)$. Thus $E$ fits at the root. A nonleaf child there would give $Y$. Consequently $W$ is a plain star of size $m+1+n$ for some $n\ge0$. See [UpperStar.star](TreeThree/UpperStar.lean) and [DoubleStar.chooseStar](TreeThree/DoubleStarTypes.lean).

## Two copies of every early row

Replace the first three moves by [five moves](TreeThree/FiveRows.lean)
$$AEE,\quad YYY,\quad ZYY,\quad U^2(E)YY,\quad [E,\ell,\ell]YY.$$
Each uses its full allowance. In the fourth and fifth moves the upper arms have different sizes. The fifth has no $E$ two levels down, which prevents an embedding from the fourth.

Every original move at index $3\le i<t$ is [fully marked](TreeThree/JointCases.lean). Replay it twice, keeping the two arms other than $W$ unchanged. Replace $W$ first by the left entry, then by the right entry of its row.

| $n$ | First | Second | Sizes |
|---:|---|---|---|
| 0 | $U(E)$ | $E$ | $m+2,m+1$ |
| 1 | $[E,P_2]$ | $[E,\ell]$ | $m+4,m+3$ |
| $\ge2$ | $[E,P_{n+1}]$ | $[E,[P_{n-1},\ell]]$ | $m+n+3$ each |

Every entry receives $E$ and misses $Y,Z,U^2(E),[E,\ell,\ell]$ and $U^2(A)$. Only the part containing $E$ can hold $A$, and that part lies at depth at most one. The additional children and paths have too small a degree. Thus the five new initial moves cannot enter.

Comparisons between images must align the unique upper arms. The size intervals for different $n$ are strictly ordered, so the two old stars match in the required direction. For $n=0,1$ the first copy is too large for the second. For larger $n$ cancel the common child $E$. This would send a path into a tree of the same size with a branching root, which is impossible. See [ChoiceArm](TreeThree/ChoiceArm.lean) and [the two-copy replay](TreeThree/DoublePlay.lean).

## Paying for the rest of the play

The new indices of the two copies are $2i-1$ and $2i$. Each costs at most two more than the original, and $2i-1\ge i+2$. At original index $t$ the new index is $2t-1$, giving $t-1$ spare vertices. From then on make one copy per original move.

1. For a marked triple take just the first choice above.
2. With a low arm $T$ and remaining arms $V,W$, use $(T,[E,V],[E,W])$.
3. Otherwise choose an unmarked arm $T$ and use $(U^2(T),[Y,V],[Y,W])$.

Case 2 has a low arm and two upper arms. The other two cases have no low arm and at most one upper arm. In case 3 the unmarked arm remains unmarked and excludes every new initial row after the first. The two guarded arms each receive $Y$. Within this case align the unmarked arms, strip the two parents and cancel common fork children. A marked image cannot enter case 3. In the opposite direction none of the three arms of case 3 can enter the coded upper arm, since each receives $U^2(A)$ or $Y$. These checks apply across the switch from two copies to one. See [reflection](TreeThree/DoubleStarBack.lean) and [prefix exclusion](TreeThree/DoubleStarSafe.lean).

The extra cost is at most $2m+6\le t-1$. The [joined play](TreeThree/DoubleStar.lean) gains $2+(t-3)=t-1$ moves, contradicting optimality. This proves that the third triple must be $ZYY$.

## What happens at the next three sizes

[Lean](TreeThree/DoubleStarLayer.lean) gives fixed tests for membership in the optimum at costs $t+2$ and $t+3$. At $t+2$ exclude exactly the successors of $AEE$ and $YYY$. At $t+3$ also exclude the successors of $ZYY$. The [test at $t+1$](TreeThree/StarOpening.lean) excludes the six immediate extensions of $AEE$. At or below $t$ all eligible shapes occur by insertion.

**Finite calculation.** Run `python3 -B tools/short_list.py` from the repository root. It uses [compressed leaf multiplicities](tools/compressed.py) at the actual $m$. The numerical enumeration at $t+2,t+3$ is separate from the Lean proofs.

At $t+3$ only triples with no low arm can be absent. Group these by their three sizes minus $m$.

| Surpluses | Total | Above $AEE$ | Above $YYY$ | Above $ZYY$ | Union |
|---|---:|---:|---:|---:|---:|
| 005 | 219 | 0 | 0 | 0 | 0 |
| 014 | 228 | 26 | 0 | 0 | 26 |
| 023 | 234 | 27 | 0 | 0 | 27 |
| 113 | 156 | 44 | 17 | 3 | 63 |
| 122 | 135 | 36 | 15 | 5 | 54 |
| All | 972 | 133 | 32 | 8 | 170 |

Extend one leaf of $E$ or $Z$ to form $G$ or $H$ respectively. The pairwise intersections are the singletons $GGY,ZGY,HYY$ in column-pair order. No triple belongs to all three. Thus 802 of these shapes occur, along with every eligible shape of this size having a low arm.

**The uncapped opening loses at both short caps.** Its cumulative omissions are $6+35=41$ through $t+2$ and $6+35+170=211$ through $t+3$. There are explicit better openings under either frozen limit.

* At $t+2$ start with $AEE,U(A)^3$. This loses $6+34=40$.
* At $t+3$ use two three-vertex stars and a star on $3m-4$ vertices, then $EEE$, then $AZZ$. This loses $6+35+158=199$.

For each competitor the program checks the required costs and noncomparisons, then counts the forbidden extensions. After the prefix, fill in all remaining eligible shapes through the cap in descending size, taking one of each up to isomorphism. Incoming comparisons from the prefix have already been removed and equal-size embeddings are reversible. This proves the strict comparison without requiring the full proposed optimality results in [Shadow](Shadow.md) or [Lookahead](Lookahead.md). It does not compare the lengths of different uncapped continuations.

[Independent reviews](PRIOR_ART.md#the-third-triple-and-the-two-copy-exchange) · [Open questions](PROGRESS.md#open-work)
