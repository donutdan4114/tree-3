# Two double elongations must come first

[The second pair](AfterSpike.md) is now also forced. The first two choices in the construction below are compulsory in every optimum at the actual pair start. The third choice remains open.

**24 December 2026 UTC.** At the first input in the [five-row formula](FivePair.md) there were ten choices for the first pair. **Only one can start a longest play.** Lengthen two different leaves of a star by one edge each, then take two copies of the resulting tree. This settles the [one-pair test](StrictSeeds.md) in the unrestricted game. The proof compares whole continuations, with no limit on the number of moves or on the eventual size of a tree.

In every longest uppercase TREE(3) play, this determines two arms of **turn 844,424,930,131,979**. The third arm follows from which of the two previous patterns occurred. The result leaves a shorter list of unknown lengths. Neither global bound changes.

## Rules and notation

Put $b=2^{48}$ and $d=b-2$. A move in the pair game is an unordered pair of one-colour trees. The sum of their vertex counts is at most $2b+2$ on the first move, increasing by one on each subsequent move. An earlier pair cannot fit in a later one by either matching. Embeddings are injective, preserve meets, allow moving roots and ignore sibling order. A tree **takes** another if the latter embeds into it.

Let $P_i,S_i$ be a path rooted at an end and a centred star on $i$ vertices. Brackets make a root with exactly the indicated children. Here $D$ makes a root with the indicated children and enough additional tips to have exactly $d$ children. Write $U$ for adding a unary parent, $E=S_b$ and $Y=D(P_2)$. Every tree in a pair must take $Y$ and miss $E$. Each such middle tree has maximum outdegree $d$ and size at least $b$. Call it strict if it has more than $b$ vertices.

[PairStart.split](TreeThree/PairStartSplit.lean) gives an independently optimal first segment consisting of pairs in which both trees are strict. The segment is nonempty by the construction below. The [four strict minima](TreeThree/StrictSeedsStart.lean), each of size $b+1$, are

$$
 C_0=B=D(P_2,P_2),\qquad C_1=I=U(Y),\qquad C_2=L=D(P_3),\qquad C_3=K=D(S_3).
$$

Lean uses $n=b-4$, calls $B$ here `StrictSeeds.spike n` and calls the plain star $E$ `StarWarm.B (n+1)`. It carries a fixed copy of $E$ in each pair calculation for a total initial cost of $3b+2$. Neither variable tree takes $E$, so this extra slot cancels in comparisons.

## Comparing all continuations at once

Take any rival first pair $(C_i,C_j)$ with $i\le j$ and $j\ne0$. Suppose its strict continuation has $m$ moves. [Inside.improve](TreeThree/InsideFirst.lean) constructs a legal strict play at the same initial allowance with at least

$$
 1000b+4m>1+m
$$

moves. The construction starts with $(B,B)$ and plays a long sequence in which both trees always carry a marker. It then encodes each move of the rival's continuation four times. Each new pair has a tree without any marker, so no earlier pair from that initial sequence can fit. The four copies make the allowance grow fast enough to pay for the encoding indefinitely.

### Playing for extra allowance

Use three markers $B,M_0=D(S_4),M_1=D([P_2,P_2])$. They have sizes $b+1,b+2,b+3$ respectively. A marked tree takes at least one marker. Start with

$$
 (B,B),\quad (M_0,B),\quad (M_0,M_0).
$$

Then fix $M_1$ in one slot. It misses both earlier markers, so none of the first three pairs can enter. The other slot has initial allowance $b+2$. Use, in order,

$$
 D(P_2,P_2,P_2),\quad D(P_3,P_3),\quad D(S_3,S_3),\quad D(P_3,S_3).
$$

Continue with $D(P_2,V)$, costing $b-1+|V|$. There is now room for $V$ to start at seven. [StarWarm.payload](TreeThree/StarWarmPayload.lean) supplies at least $2^{1000(3b-1)}$ successive trees from seven, all of size at least two and missing the star with seven children. None can hide a degree-$d$ root. Thus no variable tree in this continuation takes the earlier three extended tips or two children of size at least three. Between variable trees a comparison recovers a comparison of the payloads. A two-vertex payload is allowed here. Its variable tree is $B$ itself.

[InsideWarm.variableRow](TreeThree/InsideWarmVariable.lean) proves the variable sequence legal. [InsideWarm.supply](TreeThree/InsideWarm.lean) gives the required length $N\ge1000b$ and two marked trees in every pair. This sequence is a witness for the comparison. The argument does not force its second or later moves in optimal play.

### Encoding a tree that misses one minimum

Let $J$ be $D$ applied to a binary comb with $d+1$ forks and no unary vertices. The comb starts at a tip. Each fork adds a parent with a new tip as the other child. The tree $J$ takes $Y$ and misses $E$ and all three markers. Its size is $3b-3$.

For $i=1,2,3$, use a separate code $f_i$ on strict trees missing $C_i$. It has three properties.

* Its size is at most four times the input size.
* It misses $E$, all three markers and $J$.
* An embedding between two outputs of the same code implies an embedding of the inputs in the same direction.

For $I$, the root of the input must have degree $d$ and no child takes $Y$. Split the children into groups of $d-2$ and two. In each group add $Y$ as an extra child under a new root. Join these two trees under a binary root. This costs an extra $2b+2$. A group cannot enter an old child because of $Y$, or enter $Y$ by size. Its degree fixes the group matching, and cancelling the two copies of $Y$ recovers a child matching. See [InsideGroup.compile](TreeThree/InsideGroup.lean).

For $L$ or $K$, work recursively down the tree. Replace a leaf by $S_4$ and keep ordinary branching until the first degree-$d$ root on each branch. At that root, missing $L$ forces its children to be stars and missing $K$ forces them to be paths. In either case sizes suffice for their comparisons. In any chosen enumeration of the children, make a binary comb with $d$ successive forks, each followed down its spine by a unary run of the corresponding child size. Put this comb under $D$. The surcharge is $3d$. At equal fork count, a comparison of combs forces each run to fit in its corresponding run. A terminal cannot take $J$ by fork count. It also misses all markers. An ordinary encoded nonleaf takes $U(S_4)$ and so cannot enter a terminal or a coded leaf. These facts allow the induction to include embeddings that move the root. See [InsideTerminal.back](TreeThree/InsideTerminal.lean), [InsideMarkers](TreeThree/InsideMarkers.lean) and [InsideRay.compile](TreeThree/InsideRay.lean).

### Recovering the old pair from a comparison

Define $G_i=[J,A_i]$ for $0\le i\le3$, where $A_i$ has one path child of size $4-i$ and $i$ tip children. Each $A_i$ has five vertices and a different root degree. Write $H_i(X,p)=U^p([G_i,X])$. For the payloads used here $X$ misses $E,J$ and the three markers. The tag supplies $Y$, so the label is a strict middle tree even when $X$ is a tip. It misses all markers.

[Inside.labelBack](TreeThree/InsideTags.lean) shows that a comparison of labels, with arbitrary unary padding, forces the same index and a comparison of payloads. After removing the padding, the source fork is too large to enter the target tag and contains $J$, so cannot enter the target payload. Alignment fixes the tags by the same $J$ test. Cancelling $J$ recovers the degree of $A_i$.

Every strict pair following the rival opener admits one of these representations, after choosing the order $T,V$ of the two old trees.

| Condition | New pair |
| --- | --- |
| $T$ misses a nonzero-index minimum $C_k$ of the rival opener | $(H_k(f_k(T),p),[B,V])$ |
| Both old trees miss $B$ | $(H_0(P_1,p),[B,T,V])$ |

Indeed, if both take $C_j$, both must miss $C_i$, or the opener would enter. This gives the first case when $i>0$ and the second when $i=0$. [Inside.choose](TreeThree/InsideImage.lean) includes repeated minima.

Only the right slot takes $B$, so the slots cannot switch in a comparison. In the first case, cancel $B$ on the right and reflect the tree code on the left. In the second case, $[B,T,V]$ cannot enter a target variable missing $B$ or the target copy of $B$ itself. The fixed child must match $B$, leaving a matching of the two old trees. Thus [Inside.Image.back](TreeThree/InsideBack.lean) recovers a comparison of the old pairs in all cases.

### Paying for arbitrarily many moves

Fix one representation per old move. Use $p=3,2,1,0$ in that order. Size strictly decreases within each block. Between different blocks any comparison would give a forbidden comparison of old pairs. No marked prefix pair can enter an encoded pair because one new tree is unmarked.

Counting the fixed $E$, if the old cost was $q$, the new cost is at most $4q+10b+p$. At offset $r\ge0$ in the old continuation this is at most

$$
 4(3b+3+r)+10b+3=22b+15+4r.
$$

The available budget for the first copy is $3b+2+N+4r$. Already $N\ge19b+13$ would suffice. [Inside.replay](TreeThree/InsideReplay.lean) verifies all offsets. Hence no rival can open a longest strict segment. [Inside.first and omitted](TreeThree/InsideFirst.lean) transfer to the full pair game and rule out the test pair $(B,D(P_2,P_2,P_2))$ throughout it.

## Consequences for the exact calculation

Let $g$ be the maximum at pair allowance $2b+3$ for strict pairs in which **at least one tree misses $B$**. Let $u(v)$ be the single middle-tree maximum at **vertex allowance** $v$, following [FivePair](FivePair.md). Then [Inside.rest, after and length](TreeThree/InsideLength.lean) give

$$
 p(2)=1+g,\qquad a(2)=1+g+u(b+3+g).
$$

[PairThreshold](PairThreshold.md) indexes $u$ by spare vertices, so its argument there is $3+g$. The calculation still needs $g$, the single-tree length, the four later pair inputs and the other components of the [full reduction](Fusion.md). It allows the two types of surviving pairs to interleave. Separating them would require an additional argument.

[Inside.firstFixed and three](TreeThree/InsideFixed.lean) move the result to the actual fixed arm in the first row. The head is preserved in the transfer. For the [two possible side patterns](FivePair.md) the eighth triple must be

$$
 ([E,R_3],B,B).
$$

Here $R_3=P_3$ after the four-vertex path and $R_3=S_3$ after the four-vertex star. The cost is $(b+4)+2(b+1)=3b+6$. Adding the original five vertices gives exactly $844424930131979$. [Inside.uppercase](TreeThree/InsideBridge.lean) proves necessity for the last three turns of this eight-move opening together, in a common colour frame. It asserts no separate attainment of both alternatives in the full coloured game.

[The next size and five-row membership results](InsideFive.md) give $g\ge 2+2^{1000t}$ and a common family of compulsory terms in all five rows.

## Checks

Run the [small examples](tools/inside_opening.py) with

    python3 -B tools/inside_opening.py

For $d=7,8$ the script checks the three encodings on small trees and selected larger examples. It uses all nine rival openers, all strict arm shapes through $b+2$, all four tag cases and an example prefix ending in a two-vertex payload. Each degree gives 520 distinct input and image blocks and 270,400 ordered comparisons from shortest to longest. Every comparison between padded variants would also give this comparison. These finite checks complement the Lean proof. See the [review of earlier methods](PRIOR_ART.md#forcing-the-double-elongations).
