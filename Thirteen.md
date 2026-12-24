# Thirteen possibilities on turn 844,424,930,131,973

**Lean result, 24 December 2026 UTC.** [StarList.uppercase](TreeThree/StarListFinal.lean) describes two successive turns of every longest three-colour game. Fix the same colours and the same four-vertex branch on both turns. The three other arms are the [forced stars](StarOpening.md) on turn 844,424,930,131,972. On the next turn they have one of the thirteen forms below. Every move still has its original growing allowance. The proof gives a necessary condition. The [latest list](TwoRows.md) leaves two of these forms. We do not know which can occur in a longest play.

## Reading the list

Put $m=2^{48}-1$, $t=3m+2=844424930131967$. Stars here count vertices. For a star $S$ write $U(S)$ for a new unary parent and $L(S)$ for extending one leaf by one edge. Write

$$A=S_m,\quad E=S_{m+1},\quad Z=S_{m+2},\quad X=U(A),\quad Y=L(A).$$

The first triple is $AEE$. Products denote unordered triples. The second has total size $t+1$.

| Surpluses above $m$ | Second triples | Count |
|---|---|---:|
| 1, 1, 1 | $X^3,\ X^2Y,\ XY^2,\ Y^3,\ EX^2,\ EXY,\ EY^2$ | 7 |
| 0, 1, 2 | $ACF$ where $C$ is $X$ or $Y$ and $F$ is $Z,U(E)$ or $L(E)$ | 6 |

[StarList.thirteen and second](TreeThree/StarList.lean) give an index of cardinality thirteen and prove coverage up to mutual embedding. All rows have full cost. The theorem does not assert that there are thirteen different optimal moves. [StarBridge.block](TreeThree/StarBridge.lean) transports the ordered plays. The two original turns have a root and side branch in addition to the three arms, accounting for five extra vertices.

[The mixed delay](SecondStar.md) rules out $X^2Y$ and $XY^2$. [Four nonstar upper extensions](SecondUpper.md) and [the unary cube](CubeDelay.md) bring the verified list down to six.

## Why the list is short

In the uncapped Three game match the three arms by permutation, using injective meet-preserving embeddings with moving roots. No earlier move may match a later one. Each arm has at least three vertices. [StarHigh.high](TreeThree/StarHigh.lean) forces each arm of every one of the first $t$ moves to contain $A$. Call these arms high. Among them a middle arm misses $E$ and an upper arm contains $E$. After $AEE$, any triple of high arms has at most one upper arm.

The two delay arguments below prove restrictions on a whole initial segment. First, at least two arms must strictly exceed $m$ in size. Second, if one arm is exactly $A$, the other two cannot both miss $E$, and the only upper arm cannot equal $E$. On move two, the three available extra vertices therefore split either evenly or as $0,1,2$. In the latter case the upper arm gets the two extra vertices. [StarSizes.second](TreeThree/StarSizes.lean) proves this dichotomy.

The only one-vertex extensions of a star are adding a root leaf, adding a unary parent or extending a leaf. [StarForms.classify](TreeThree/StarForms.lean) names all three, using the root and child argument of [OpeningSix.star](TreeThree/OpeningSixStar.lean). In the equal case the only choices are $E,X,Y$ and at most one $E$ occurs. In the unequal case the middle extension has just two choices and the upper arm is a one-vertex extension of $E$. This gives the displayed list without enumerating the earlier [57-row superset](AfterStars.md).

## Two equal stars and an arbitrary third arm

Write $k=2^{999t}$. [StarDelay.early and forced](TreeThree/StarDelay.lean) prove two statements for every tree $B$ with $|B|\le t+k$.

* No move in the first $k$ positions of a longest play embeds into $(A,A,B)$.
* Every eligible triple of total cost at most $t+k$ embedding into $(A,A,B)$ occurs in that play. In particular $(A,A,B)$ itself occurs for every $3\le |B|\le t+k-2m$.

Suppose the move at zero-based position $p<k$ embeds into this target. No subsequent move can contain the target. Drop the prefix through position $p$. Use [the long preliminary play](TreeThree/StarWarm.lean), whose length is at least $2^{1000t}$. Its triples are all high with at least two arms strictly larger than $A$.

Replay each old suffix move once by the [repeated-minimum construction](Balance.md#splitting-the-two-spare-vertices). A low arm stays unchanged while both other arms receive a fork with $A$. If all arms are high, every arm must miss $B$. Pack those three arms beside $B$ under a new root, with two separate copies of $A$ as the other two arms. [StarSpare.replayWith](TreeThree/StarSpare.lean) bounds the extra cost by $2m+|B|+1$. The difference from the opening exchange is that $B$ may now be arbitrary, and we drop the entire prefix.

The preliminary play pays $p+1+2m+|B|+1$ and is strictly longer than the prefix. The one-unit increment pays every subsequent move. This contradicts optimality. At the cut after $k$ moves every indicated triple is still unblocked and affordable. [Insertion](TreeThree/Insertion.lean) forces its occurrence.

For the first $t$ moves, each arm contains $A$. If two arms have size at most $m$, they equal $A$ up to shape by the equal-size reversal lemma. Take the third arm for $B$. Its size fits the preceding bound, a contradiction. This proves [StarDelay.two](TreeThree/StarDelay.lean).

## A star and two bounded arms

Suppose $|C|,|D|\le 2t$, $E$ does not enter $C$, and either $E$ does not enter $D$ or $D$ enters $E$. Then [MiddleDelay.early and forced](TreeThree/MiddleDelay.lean) show that no move among the first $t$ embeds into $(A,C,D)$. Every eligible triple below such a target with **total** cost at most $2t$ is compulsory.

Set $d=m-1$. Write $P$ and $R$ for the full $d$-ary trees of heights $2t$ and $4t$, counting edges as in Lean. Every relevant arm avoiding $E$ fits $P$ by [FullSize.fit](TreeThree/FullSize.lean). Use the [three types of replay](StarOpening.md#three-types-of-later-moves) after dropping the entire prefix through a proposed blocker, at index $p<t$. Where that proof uses two fixed full trees, use $P,R$.

If both $C,D$ fit $P$, at least two arms of each all-high suffix move avoid $P$. Otherwise the pair would receive $C,D$ and the remaining arm would receive $A$. If $D$ fits $E$, reserve any upper arm for $D$. Both remaining arms then avoid $C$, hence $P$. With no upper arm, use the all-middle replay. The low-arm case is unchanged. [FullCode.compile](TreeThree/FullCode.lean) encodes $P$-avoiders as trees missing both $R$ and $E$. The marker $R$ contains $A$ and misses $E$. These are the same separation tests as before.

Take $b=d|R|+4$ descending copies per old move. The fixed overhead $3(d+2)+3+|R|$ is at most $b$ by $|R|\ge d+1$ and $d\ge6$. [StarHigh.pay](TreeThree/StarHigh.lean) covers $b(t+p+1)+2b$ from the preliminary play. [StarTypes.excludeAt](TreeThree/StarTypesReplay.lean) checks the replacement under the unchanged one-vertex increment. Insertion at the cut after $t$ moves now gives the claimed membership through $2t$ inclusive.

[Searches and reviewer questions](PRIOR_ART.md#two-delays-after-the-stars) · [Verification](verification.txt) · [Research index](RESEARCH.md)
