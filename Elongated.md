# Three elongated stars are compulsory

**24 December 2026 UTC.** In every longest TREE(3) game, turn **844,424,930,131,973** has three identical large arms. Start with the smaller star on the previous turn and extend one leaf by one edge. Use that tree in all three places. On turn **844,424,930,131,974** two such arms stay. The third is a larger star or a star with a unary parent. [JointForce.uppercase](TreeThree/JointBridge.lean) checks the three consecutive turns in a single colour frame.

Use the [uncapped Three game](TwoRows.md) with $m=2^{48}-1$, $d=m-1$, $t=3m+2=844424930131967$. At zero-based index $i$ the three arms have total size at most $t+i$ and individual sizes at least three. They match up to permutation, with unordered siblings and moving-root injective meet-preserving embeddings. Write $T\le V$ for such an embedding. A move **blocks** a target when it embeds into that target.

Write $A,E,Z$ for stars on $m,m+1,m+2$ vertices. Use $U$ for adding one unary parent, $Y$ for extending a leaf of $A$, $\ell$ for a leaf and brackets for a new root over a list of children. Lean uses $k=m-2$, with $B$ for $E$ and $J$ for $Y$. A low arm misses $A$. A middle arm receives $A$ and misses $E$. An upper arm receives $E$. An arm is marked if it receives $E$ or $Y$.

## What replaces an early blocker

[The previous result](TwoRows.md) gave $AEE$ followed by either $YYY$ or $EYY$. We use the effect of **both** of these moves on the rest of the game. Suppose a move at index $2\le p<K=2^{999t}$ blocks another target. Remove everything through index $p$. Replace it by the [following play](TreeThree/JointWarm.lean) of length $q\ge 2^{1000t}$.

| Index | Triple | Cost |
|---|---|---|
| 0 | $AEE$ | $t$ |
| 1 | $YYY$ | $t+1$ |
| 2 | $ZYY$ | $t+2$ |
| 3 | $U(E)U(Y)Y$ | $t+3$ |
| 4 | $U^3(E)YY$ | $t+4$ |
| 5 | $U^2(E)YY$ | $t+3$ |
| 6 | $[E,\ell]YY$ | $t+3$ |
| 7 onward | $U(E)YH(V)$ | at most $t+i$ |

Here $H(V)$ has $d-1$ leaf children and one child $V$. Use the [long sequence of trees starting at size seven](TreeThree/StarWarmPayload.lean). The [order check](TreeThree/JointWarmRows.lean) uses the different root degrees at 5 and 6 and the absence of $U(Y)$ from $H(V)$. Every row is high in every arm. After the opening every arm is marked and either all receive $Y$ or an upper arm is strictly larger than $E$.

For the replacement to win it suffices to replay every remaining move, avoiding the new prefix, so that a comparison between images implies the corresponding comparison between old moves. [JointForce.exchange](TreeThree/JointExchange.lean) checks the gain. The first construction costs at most $20t$ extra per move. The other two use groups of $b=2^{600}$ copies with $b-1$ down to zero unary parents added to the final arm. The unpadded cost at old cost $r$ is at most $br+b$. The first group fits since $b(t+p+3)\le 2bK\le q$. The decreasing sizes preclude comparisons within the group, and the group buys $b$ more vertices for the next one. The padded arms branch before padding, so the [comparison proof](TreeThree/JointReflect.lean) can strip the unary parents.

## Every early arm has a mark

At indices $2\le p<t$ every arm receives $A$ by [StarHigh.high](TreeThree/StarHigh.lean). If some arm $C$ misses both marks, orient the triple as $CVL$ with $V$ missing $E$. Otherwise $AEE$ enters. Use this very triple as the blocked target. Put
$$F=[E,Y,L],\qquad G=[Y,C,V],\qquad D=[G,G].$$

[Four cases](TreeThree/JointQuietTypes.lean) cover the entire suffix.

1. With a low arm $T$, use $(T,[E,U_1],[E,W])$ for remaining arms $U_1,W$.
2. If high and all arms miss $F$, use $(U(C),U(C),[F,T,U_1,W])$.
3. Otherwise one upper arm $W$ receives $F$. If one other arm $U_1$ receives $G$, the remaining arm $T$ misses $C$ by exclusion of $CVL$ and $Y$ by exclusion of the second row. Use $(T,[D,U_1],[E,W])$.
4. If neither remaining arm receives $G$, use $(C,[G,T,U_1],[E,W])$.

The low case separates by its low arm and two upper arms. In the last three cases there is exactly one upper arm and an unmarked slot, excluding the new prefix. For comparisons between these types, $U(C)$ cannot enter either $C$ or the raw $T$, and the larger packets exceed $U(C)$ in size. Both middle outputs of case 4 receive $C$, excluding entry into $T$ in case 3. In the other direction $D$ cannot enter $[G,T,U_1]$ of case 4. Only one child receives $G$, and descent also fails. Within a case, cancel common fork children or align the unique marker. See [separation](TreeThree/JointQuietOne.lean), [reflection](TreeThree/JointQuietReflect.lean) and [cost](TreeThree/JointQuiet.lean). This proves [JointForce.marked](TreeThree/JointCases.lean).

## Why the mixed second row loses

Assume $EYY$ follows $AEE$. Then any fully marked high move has no upper arm. Two upper arms would admit the opening, and one would admit the second row. In particular the third triple has three arms receiving $Y$. Since each costs at least $m+1$ and the budget is $3m+4$, at least two equal $Y$ up to embedding. Write this triple as $YYM$.

Every later fully marked high move misses $M$ in all three arms. The [replacement](TreeThree/JointMarked.lean) uses three cases before padding.

* With a low arm use case 1 above.
* With a high unmarked arm $T$ use $(T,[Y,U_1],[Y,W])$.
* With all arms marked use $(Y,E,[M,T,U_1,W])$.

The packet misses $E$, contains $Y$ and is strictly larger than $Y$. The literal $E$ excludes the all-$Y$ row and cannot take any larger upper arm of the preliminary play. Two guarded arms in the unmarked case exceed $|E|$, whereas only one arm of the last case does so before padding. In reverse all three marked arms need marks. The [padding proof](TreeThree/JointKit.lean) keeps these exclusions valid. The marker $M$ recovers the original triple from a comparison of packets.

Thus the mixed row would admit a longer play. [JointForce.second and answers](TreeThree/JointSecond.lean) force $YYY$ and settle all [three questions](AfterStars.md#three-fixed-questions-on-six-rows). In particular $ZYY$ must occur somewhere. The [finite enumeration](TwoRows.md#what-the-remaining-question-controls) now gives **35 omissions at cost $t+2$**, with 218 of the 253 all-high triples present. There are six earlier omissions at $t+1$, giving 41 through the two increases. The numerical enumeration remains separate from the Lean proof. A finite cap with a projected loss of [40](Shadow.md) selects a different opening.

## A delayed family and the third triple

For **every** tree $M$ missing $E$ with $|M|\le2^{590}$, no blocker of $EYM$ occurs before $K$. Every eligible predecessor occurs after the first $K$ moves. The first two rows miss this target. For a later blocker use the same low and unmarked images. A fully marked high move now has one upper arm $W$ missing $Y$ and two middle arms $T,V$ receiving $Y$. Both middle arms must miss $M$.

Use [WordObstruction.escape](TreeThree/WordEscape.lean) to encode $W$ by $c(W)$ missing $E$ and a fixed tree $P$ with two extended leaves. It costs at most $d|W|$ and reflects comparisons. Put
$$G=[M,P,Y],\qquad R=[G,G].$$
Use the [unpadded image](TreeThree/UpperPack.lean)
$$\big(Y,E,[R,c(W),[G,T,V]]\big).$$
Neither $T$ nor $V$ receives $G$, and the encoded upper misses $P$. The doubled marker forces alignment. The inner packet cannot enter the encoded upper because it contains $P$. The unpadded cost is $|c(W)|+|T|+|V|+8m+17+3|M|$. This proves [delay and insertion](TreeThree/JointThird.lean) and settles the $EYQ$ family for small $Q$ in [the earlier dichotomy](JointDelay.md).

In the actual third move the upper arm cannot be $E$. Otherwise at least one middle arm equals $Y$ by the budget, giving exactly a forbidden $EYM$. So both middle arms equal $Y$, and the upper arm is a one-vertex extension of $E$ missing $Y$. Extending a leaf fails. The only possibilities are **$ZYY$ and $U(E)YY$** by [ThirdShape.pick](TreeThree/ThirdShape.lean). [A subsequent proof](ThirdStar.md) forces the larger plain star. Neither global bound changes.

[Searches and independent checks](PRIOR_ART.md#the-forced-second-triple) · [What remains](PROGRESS.md#open-work)
