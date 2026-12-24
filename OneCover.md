# One spare vertex and a choice of three trees

**24 December 2026 UTC.** Suppose one tree must come from an upper class and the other two from a middle class. Give the player just one vertex to spend above the three minima. [Every longest play spends it on the upper tree](TreeThree/OneCoverOpen.lean) under the hypotheses below. Even a single available extension is enough. If that extension is below every larger upper, this resolves the entire upper choice. The exact length then requires just one pair length.

This note gives the Lean results needed for the size-one and size-two steps of [the five-row formula](FivePair.md). [The first application in III.a](FourthStar.md) is verified. [The next choice in III.b](FifthStar.md) is also verified. [Part III.c](FivePair.md) uses the one-cover case at the last step. Neither endpoint of the TREE(3) interval changes.

## Game and exact formulas

Use the actual $b=2^{48}$ and $t=3b-1$. Let $E$ be the star on $b$ vertices and $Y$ the tree made by adding one vertex at a leaf of the star on $b-1$ vertices. A tree **receives** another when the latter embeds into it. Embeddings are injective, preserve meets and may move the root. Siblings are unordered.

* An upper tree receives $E$ and misses $Y$. Let $P$ be a set of upper trees with a least tree $L$ of size $h$. Call a member of size $h+1$ a cover.
* A middle tree receives $Y$ and misses $E$. Its minimum is $Y$.
* Play one member of $P$ and an unordered pair of middle trees. Their total size allowance grows by one at every move. No earlier triple may embed into a later one. [The upper slot is forced in comparisons](TreeThree/MarkedProduct.lean), and either matching is allowed on the middle pair.

Write $a(r)$ for the maximum length of just the middle pair game from total size $2b+r$. In Lean this uses [MiddleCut.Pairs](TreeThree/MiddleBase.lean) with an extra fixed $E$ of cost $b$, so its displayed starting budget is $3b+r$. At $r=2$ the [pair division](PairThreshold.md) already applies. The new formulas are as follows.

| Initial triple allowance | Assumptions | Length of every longest play |
| --- | --- | --- |
| $h+2b+1$ | $h\le6b-1$, a cover exists and every cover embeds into every member larger than $L$ | $1+a(2)$ |
| $h+2b+2$ | $h\le b+3$, closure above $L$ as below, comparison by size within $P$ and members of sizes $h+1,h+2$ | $1+a(2)+a(3+a(2))$ |

[OneCover.row and length](TreeThree/OneCoverRow.lean) and [OneCover.twoRows and twoLength](TreeThree/OneCoverTwo.lean) also give the order of play. In the first case the upper tree has size $h+1$ for one move, then size $h$ throughout. In the second it has size $h+2$ for one move, then $h+1$ for one complete pair game, then $h$ for the next. Each drop frees one extra vertex alongside the ordinary increment. Thus after $a(2)$ moves in the first row, the second row starts at pair excess $3+a(2)$. Both rows must be independently optimal.

The second line applies in particular to chains with a cap at or above the initial excess, provided they are realized by upper trees satisfying the stated closure. The proof of twoRows needs only the cover condition from the first line at the bottom two levels. It allows branching above them. Neither line computes $a(2)$.

## Why the upper must change first

Here only one cover needs to exist. No closure or comparability between other uppers is required. In [OneCover.opening](TreeThree/OneCoverOpen.lean) the exact price condition for this argument at $s=h+2b+1$ is

$$
  d(s+1)+4s < 2^{1000t},\qquad d=b-2.
$$

[OneCover.enough](TreeThree/OneCoverStart.lean) includes $s\le8b$. This is a sufficient range. The proof does not give a sharp threshold.

1. Suppose the first move leaves the upper at its minimum. Then it is $(L,Y,D)$ up to shape, with $b\le |D|\le b+1$. Every later middle tree misses $D$. Otherwise the opening would enter that later triple.
2. Apply [the pair replay](TreeThree/MiddleReplay.lean) with markers $Y,D$. It produces $d$ copies per old subsequent move, starting at allowance $d(s+1)+4s$. The first case of [the code](TreeThree/MiddlePacketImage.lean) is impossible because every middle tree receives $Y$. All terms have the form $(E,R,Q)$ with the **same** $R$ of size $2b+5$. A comparison recovers the old upper and the old unordered pair. The copies of each term run through decreasing unary stem lengths.
3. [Lower the fixed arm](TreeThree/OneCoverReplay.lean) from $R$ to $Y$. A comparison now implies a comparison of the two variable arms $Q,Q'$ even when they swap with the minimum, by transitivity. Hence it would already have been a comparison before lowering. The size decreases. Crucially, no pair of two strictly larger middle trees enters any of these new pairs.
4. Open with any cover and $Y,Y$. From then on keep the upper at $L$. At the next allowance the middle pair gets $2b+2$. [PairStart.runPrefix](TreeThree/PairStartSupply.lean) supplies at least $n$ strict pairs for **every** $n<2^{1000t}$. Take $n=d(s+1)+4s$. They pay for the replay and none enters it. [Transferring the entire row](TreeThree/LeastFixed.lean) from a fixed $E$ to a fixed $L$ preserves its pair allowance. This makes the play strictly longer, even if there was no old suffix.

This proves the opening. [OneCover.reduce](TreeThree/OneCoverOpen.lean) then removes all uppers receiving the chosen cover and keeps exactly the optimal residual game. When each cover enters every strictly larger-than-minimum upper, only the fixed $L$ row remains. No classification of the one-vertex extensions of $Y$ is needed.

## The general division above a least upper

Suppose now that $h\le b+3$ and $P$ is closed downwards above $L$. This means that $L\le V\le W$ and $W\in P$ imply $V\in P$. The initial allowance is $h+2b+r$. Assume either

* $r\ge2$ and at least one cover exists, or
* $r\ge1$ and at least two incomparable covers exist.

[LeastUpper.split](TreeThree/LeastOffer.lean) proves that every optimum plays an optimal block of uppers strictly above $L$, followed by an optimal block fixed at $L$. If the first block has length $q$, then [LeastUpper.length](TreeThree/LeastFixed.lean) gives total length $q+a(r+q)$. The first block has at least $2^{1000t}$ moves. This last assertion uses the stronger hypotheses here. A single cover at one spare unit can instead give a first block of length one.

The proof uses [the two replay forms](TreeThree/LeastReplay.lean), [a short-budget construction](TreeThree/LeastWarm.lean), [interpolation](TreeThree/LeastTrim.lean) and [two variable stems](TreeThree/LeastRows.lean) to rule out returning to larger uppers. The [general reordering lemma](TreeThree/TrioCutOpt.lean) then gives the split and independent optimality. See [part I](FiveUpper.md#i-a-cut-for-domains-with-very-small-least-element) for the argument.

For the second formula in the table, apply this division with $r=2$. Restrict the first block to uppers strictly larger than $L$. The next minimum has size $h+1$. Its first allowance gives exactly one spare vertex, so the preceding one-cover argument applies to that block. This is why a proof just for two available covers would be insufficient for the second formula.

## Reproduction

Run the [main verification](README.md#reproduce-the-verification). The separate [finite comparison test](tools/one_cover.py) uses a small-tree embedding oracle to check the second replay form, costs, protection and reflected comparisons at degrees 4, 6 and 8. It compares an unpadded source with a maximally padded target. These tests do not solve any maximum.

    python3 -B tools/one_cover.py
    python3 -B tools/one_cover.py --full

[One-cover and row searches](PRIOR_ART.md#one-cover-and-two-successive-rows) · [Earlier upper division review](PRIOR_ART.md#eliminating-the-upper-arm)
