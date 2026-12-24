# Two tips and three entire pair games

**24 December 2026 UTC.** On turn **844,424,930,131,976** every longest TREE(3) play has two elongated stars and a third arm whose root has a large star and two leaves for children. The original root and four-vertex branch stay in place. [SideSteps.uppercase](TreeThree/SideStepsBridge.lean) gives all five triples in a common colour frame and verifies the new size. The same argument determines where three entire pair games occur.

## What this removes from the length calculation

Use $b=2^{48}$, $t=3b-1$ and the [fourth-triple notation](FourthStar.md). A plain star $E$ has $b$ vertices. The elongated star $Y$ extends a leaf of a star on $b-1$ vertices. The larger plain star $Z$ has $b+1$ vertices. Brackets mean a new root, $U$ a unary parent, $\ell$ a tip, $P_i$ a path on $i$ vertices rooted at an end and $S_i$ a centred star on $i$ vertices. Comparisons use injective meet preservation with moving roots, unordered siblings and matching of the three arms by any bijection. A previous move may not enter a later move. Total allowance grows by one per turn.

In the part following the first two triples, each move has one upper arm receiving $E$ but missing $Y$, and two middle arms receiving $Y$ but missing $E$. An embedding must match the upper arms. Write $a(r)$ for the length of an optimum on the unordered middle pair from total allowance $2b+r$.

After the five known moves, the next part has upper trees of the form $[E,T]$, with a **single** side tree $T$ of size at least two. The upper must miss $Y,Z,U^2E$. Write $q$ for the length of this game starting at total allowance $t+5$. In Lean the predicate [One](TreeThree/SideStepsFirst.lean) specifies the restrictions by embeddings. The table gives the three fixed rows that come immediately afterwards.

| Upper held fixed | Excess over $2b$ for the middle pair at the start | Row length |
| --- | ---: | ---: |
| $[E,\ell]$ | $2+q$ | $a_1=a(2+q)$ |
| $UE$ | $3+q+a_1$ | $a_2=a(3+q+a_1)$ |
| $E$ | $4+q+a_1+a_2$ | $a_3=a(4+q+a_1+a_2)$ |

[SideSteps.stages](TreeThree/SideStepsFifth.lean) proves the order in every optimum. [SideSteps.length](TreeThree/SideStepsLength.lean) gives the exact relation for the unrestricted Three game at the actual start. With $v=5+q+a_1+a_2+a_3$, its length is $v$ plus the optimal [unmarked remainder](MarkedBlock.md) starting at $t+v$. The pair maxima in Lean include a fixed $E$ in their displayed allowance. No numerical value of $q$ or $a(r)$ is inferred. Neither global bound changes.

## Separating the last two variable upper levels

[The fourth move](FourthStar.md) leaves an independent game with uppers receiving $UE$ but missing $U^2E,Y,Z$. Therefore a copy of $E$ is a whole child of the root. A larger child receiving $E$ would receive $UE$, putting $U^2E$ inside the upper. [SideSteps.front](TreeThree/SideStepsFront.lean) puts that child in the first position for the proof. The children remain unordered.

At allowance $t+4=3b+3$ there are two spare vertices above the minimum $UE,Y,Y$. Apply the [general upper division](OneCover.md#the-general-division-above-a-least-upper) to set aside the fixed $UE$ row. All larger uppers now receive $[E,\ell]$. This new minimum has two covers, namely $[E,\ell,\ell]$ and $[E,P_2]$. Apply the same division with a single spare vertex to set aside the fixed $[E,\ell]$ row. Both fixed rows are separately optimal. The previously known final $E$ row follows them.

In the remaining part the first upper must be one of the two covers, accompanied by $Y,Y$. Indeed, a nonleaf side gives a copy of $[E,P_2]$. If it is absent, [all other children are tips](TreeThree/SideStepsTips.lean) and at least two are needed. Both covers cost $b+3$, leaving only $2b$ for the middle trees.

## Why the edge loses

If the edge comes first, the surviving upper trees in this part are ordered by their number of tips beside $E$. The smallest has two tips, and three are permitted. The next allowance gives one spare vertex, so [the one-cover rule forces three tips followed by a complete two-tip row](TreeThree/SideStepsBare.lean).

The [shorter exchange proof](TreeThree/SideStepsLong.lean) uses $Y,Y$ with each of the following initial uppers.

| | Hypothetical play | Longer play |
| --- | --- | --- |
| Initial uppers | $[E,P_2]$, $[E,\ell,\ell,\ell]$ | $[E,\ell,\ell]$, $[E,S_3]$, $[E,P_3]$ |
| Upper on the complete row | $[E,\ell,\ell]$ | $[E,P_2]$ |

The new costs are $3b+3,3b+4,3b+4$. All fit. The three-child root of the first upper cannot enter a binary root, and a dive fails by size. The fork $S_3$ cannot enter $P_3$. The last two uppers are both larger than the one used for the row. Moving this row preserves its upper size and every middle comparison while giving it one additional turn of allowance. The gain of one contradicts optimality.

This forces the two tips. The remaining uppers miss $[E,\ell,\ell]$, so there is room for only one child beside the designated star. That child is a nonleaf. This is the single-side game above. The [remaining part of the proposed reduction](FiveUpper.md#iiic-the-single-side) seeks to replace its maximum by two further pair rows.

[Independent comparison checks](tools/fifth_star.py) · [Prior work and reviewer questions](PRIOR_ART.md#the-fifth-triple)

    python3 -B tools/fifth_star.py
