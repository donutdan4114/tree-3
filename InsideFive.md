# The same compulsory trees in five different rows

**24 December 2026 UTC.** Every longest TREE(3) history contains **five copies of an entire family**, each with a different surrounding tree. A direct formula counts that family by size. The additional moves at larger sizes still need to be determined. Neither global bound changes.

## Which trees are compulsory?

Set $b=2^{48}=281474976710656$, $d=b-2$, $t=3b-1=844424930131967$ and

$$
 N=2^{1000t},\qquad V=b+5+N.
$$

Use $P_i$ for an end-rooted path on $i$ vertices and $S_i$ for a centred star on $i$ vertices. Write $E=S_b$ and extend one leaf of $S_{b-1}$ by one edge to make $Y$. A **middle tree** is a one-colour tree taking $Y$ and missing $E$. Equivalently, it has at most $d$ children at each vertex, with a vertex having $d$ children of which at least one is a nonleaf. Embeddings are injective and preserve meets. Roots may move and sibling order is immaterial.

Take **any** middle tree $T$ with at most $V$ vertices. In each of the [five consecutive pair rows](FivePair.md), the triple $(W,Y,T)$ must appear, up to mutual embedding. Brackets make a new parent of the listed children. The five choices of $W$, in order, are

$$
 [E,R_3],\quad [E,P_2],\quad [E,P_1],\quad [E],\quad E.
$$

Here $R_3$ is the three-vertex side determined by [the previous two turns](InsideOpening.md). [InsideDepth.five](TreeThree/InsideFive.lean) proves simultaneous membership in the triple game. [InsideDepth.uppercase](TreeThree/InsideFiveBridge.lean) gives **one common choice of colours, frame and side for all these terms together** in every longest original play. The original cost adds five vertices. The five fixed arms have sizes $b+4,b+3,b+2,b+1,b$ respectively.

## Why they must all appear

At every starting allowance $2b+r$ with $r\ge2$, a longest pair play has two consecutive independently optimal parts. First both trees are strictly larger than $Y$. Then one tree is fixed at $Y$. The [pair division](PairThreshold.md) is essential because the terms to be counted all lie in the second part.

1. The [three initial pairs](TreeThree/InsideWarm.lean) can be followed by the **entire** [variable sequence](TreeThree/InsideWarmVariable.lean) of at least $N$ moves. Thus the strict length $p(r)\ge3+N$. At $r=2$, the residual maximum $g$ after the forced opening satisfies $g\ge2+N$. [InsideDepth.enough and continuation](TreeThree/InsideDepth.lean) keep this much of the earlier construction.
2. The starting allowance for the remaining tree is $b+r+p(r)\ge V$. Every allowed tree affordable on the first turn of an optimal game must appear in it. Otherwise insert it just before the first term entering it, or append it if none exists. Transitivity, the missing shape and increasing budgets make the longer play legal. See [initial affordability](TreeThree/Insertion.lean).
3. [InsideDepth.middle and fixed](TreeThree/InsideFive.lean) apply this argument to each pair row. The proof temporarily replaces $W$ by $E$, shifting the budget by the exact size difference. Since a middle tree never takes $E$, the upper slot is forced in comparisons. Changing the upper back preserves membership. The [original colour correspondence](TreeThree/StarBridge.lean) then preserves all these comparisons in both directions.

Separately, [InsideNext.price](TreeThree/InsideNext.lean) shows that in the first strict game the term after the two double elongations has sizes $b+1,b+2$ in some order. The lower bound on $g$ guarantees this next move exists. If it cost less, extend one arm by a unary parent while keeping the arm missing the double elongation unchanged. This gives an affordable strict extension, contradicting [the general extension test](TreeThree/SecondCap.lean). This leaves the two shapes undecided.

## A family with many branching levels

[InsideDepth.Full](TreeThree/InsideFull.lean) builds a tree by choosing either three-vertex shape independently at every bottom slot and then joining groups of $d$ children at a time, for $i+1$ full levels. Its size is

$$
 W_0=1+3d,\qquad W_{i+1}=1+dW_i.
$$

Every member is middle. Its root already takes $Y$ and all degrees are at most $d$. The [size calculation](TreeThree/InsideDepth.lean) gives $W_i+1\le4d^{i+1}$. For $0\le i\le20t$,

$$
 1000W_i\le 2^{12+48(20t+1)}\le 2^{1000t}.
$$

Thus [InsideDepth.inAll](TreeThree/InsideFiveBridge.lean) forces **every such shape** through $i=16888498602639340$ in each of the five settings. This statement concerns membership. It leaves the position of the first occurrence open.

## Counting the compulsory terms

The counting argument here uses [classical multiset enumeration](https://users.math.msu.edu/users/magyarp/Math482/Otter-Trees.pdf#page=4) and is separate from the Lean membership statements. Let $A_m$ count all rooted unordered tree shapes of size $m$ and maximum outdegree at most $d$. Let $H_m$ count those missing $Y$. For a sequence $C$ put

$$
 F_k(C,m)=\sum_{j=0}^{k}[z^{m-1}u^j]
 \prod_{s=1}^{m-1}(1-uz^s)^{-C_s}.
$$

Each child of size $s$ contributes $uz^s$. It can be repeated with arbitrary multiplicity. The product gives one geometric series per child shape. The coefficient counts multisets with $j$ children of total size $m-1$. Start with the empty product at $m=1$ and use

$$
 A_m=F_d(A,m),\qquad H_m=F_{d-1}(H,m)+\mathbf 1_{\{m=d+1\}}.
$$

In a tree missing $Y$, any degree-$d$ vertex must have only tips as children. This gives the single extra allowed root in the second formula. All its other roots have at most $d-1$ children and each child must itself miss $Y$. Consequently the exact number of distinct terms **of the displayed form with $|T|\le V$**, across these five rows, is

$$
 5\sum_{m=1}^{V}(A_m-H_m).
$$

Indeed $W$ is the only slot taking $E$, so different sizes of $W$ give different shapes. Within one row cancel the common $Y$. Mutual embeddings of finite trees imply isomorphism, and the original frame reflects comparisons. No shape can occur twice in a legal play. The smaller family of full levels alone has $d+1$ shapes at $i=0$, and $\binom{a+d-1}{d}$ shapes at the next level given $a$ at the current level.

This calculation counts a specified subset. The membership theorem allows a larger tree to occur even before the last small one is played. Treating the count as a consecutive initial segment would require a separate exchange argument. Even in the single-tree part, we still need the number of terms larger than $V$ in an optimum.

## Reproducible checks

Run the [small examples](tools/inside_five.py) with

    python3 -B tools/inside_five.py

For $d=3,4,5,7,8$ the script compares both recurrences with explicit tree enumeration through 12 vertices and checks that both side choices give five distinct settings. It also enumerates the smaller family at $d=2,3,7$ for a few levels and checks the exponent comparison at the actual parameters. See the [prior methods and review](PRIOR_ART.md#compulsory-families-in-five-rows).
