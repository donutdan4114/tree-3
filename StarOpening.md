# Three compulsory stars in the uncapped game

**Lean verifies the first move of the Three block and the entire next cost layer, 24 December 2026 UTC.** This is a statement about every optimum in the growing game. The second move and the block length are still unknown. [Further exchanges](CubeDelay.md#six-possibilities-for-turn-844424930131973) restrict the next triple to six possibilities.

[Actual Three game](TreeThree/StarOpening.lean) · [Return to the original colours](TreeThree/StarFinal.lean) · [Six omissions](TreeThree/StarChoice.lean) · [Verification transcript](verification.txt)

Use the exact [Three rules](Counting.md). The three arms are unordered rooted trees of at least three vertices. Match by permutation and injective meet-preserving embeddings with moving roots. No earlier move may enter a later move. The allowance for total cost at index $i$ is $t+i$. Put

$$m=281474976710655,\quad t=3m+2=844424930131967,\quad A=S_m,\quad E=S_{m+1},$$

where $S_n$ is the star on $n$ vertices. The unique opening up to shape is

$$\boxed{(A,E,E)}.$$

In the [original uppercase game](TreeThree/StarFinal.lean) the move on turn 844,424,930,131,972 has a root, a four-vertex branch and the three stars. The two larger stars each have $2^{48}$ vertices. The four-vertex branch has a unary root above either a path or a fork of size three. [StarBridge.block](TreeThree/StarBridge.lean) extracts the entire optimal Three block in order from an arbitrary longest three-colour history, with a single choice of colours and side branch. The image adds exactly five vertices and reflects matching. The formal statements compare shapes by embeddings in both directions.

[Part one](Balance.md) reduces the full-cost opening to $(A,C,D)$, where $C,D$ are one-vertex extensions of $A$. It uses [a mixed replay](OneArm.md), a rank code and a separate exchange when the opening has two arms equal to $A$. Here we eliminate every remaining pair except $E,E$.

## Three types of later moves

[Classifying and reflecting the three types](TreeThree/StarTypes.lean) · [Building the longer play](TreeThree/StarTypesReplay.lean)

Suppose $C\ne E$ after reordering. Call an arm high when it contains $A$. Put $d=m-1$, and let $D_j$ be the complete $d$-ary tree of height $j$ in vertices. Every one-vertex extension of $A$ other than $E$ enters $D_3$. We use $F_M(U)$ for a root on $M,U$ and the degree-$d$ [rank code](Balance.md#the-rank-code-with-the-same-degree-bound) at budget three, **without** the final unary padding. Write $K$ for this code. An input avoiding $D_3$ has rank at most two. Its output has rank six and degree at most $d$. The updated [Lean construction](TreeThree/StarTypesReplay.lean) first enlarges the input marker to $D_4$ and still uses $D_7$ as the output marker. Each arm known to enter $D_3$ enters $D_4$ as well. This allows the same proof to handle [variable heights](Thirteen.md#a-star-and-two-bounded-arms).

Classify each move of the original suffix once.

1. If an arm $L$ misses $A$, use $(L,F_E(U),F_E(V))$ for the other arms $U,V$.
2. If all are high, $D=E$, and none contains $E$, apply $F_A$ to all three. All outputs are strictly larger than $A$ and still miss $E$ by degree.
3. Otherwise all are high and two arms $U,V$ avoid $D_3$. Indeed, if $D\ne E$, two arms containing $D_3$ would take $C,D$ and leave the third for $A$. If $D=E$, reserve an arm containing $E$ and observe that both others must avoid $C$. Call the remaining arm $W$. Use
   $$(A,R,F_E(W)),\qquad R=\operatorname{node}[D_7,K(U),K(V)].$$

Each $R$ contains $A$ and avoids $E$ by degree. The three types have respectively two, zero and one arms containing $E$. The first cannot receive a comparison from either other type since one arm is low. The third cannot receive one from the second because its first arm is exactly $A$. In the opposite directions count arms containing $E$.

Within types 1 and 2 cancel the common fork guards. Within type 3 the only arm containing $E$ is forced and $R$ is too large to fit $A$. A comparison of $R$ with $R'$ cannot dive into $D_7$ by size or into either code by rank. The marker must take the marker. The remaining two codes reflect the original pair in some order.

Replace each move by $B=2^{600}$ copies, adding $j=B-1,\ldots,0$ unary parents to one guarded fork. This preserves all the arguments, including cancellation since the forks branch. Within a group total sizes strictly decrease. At original allowance $r$ every copy costs at most $Br+2B$. Indeed $|D_7|<d^7<2^{336}$ and the code uses at most $d$ such markers, a root and one list node on average per vertex. The sum of the two fixed arms' overheads, the guard and the marker is less than $B$.

## A long enough beginning

The finite construction below explains the third exchange. The Lean proof uses the [shared beginning](#one-preliminary-play-suffices) below instead of the last three rows of the table.

Write $X$ for adding a unary parent and $H(W)$ for the root on $m-2$ leaves and $W$. For the small-degree inputs below it contains $A$, misses $XA$ and $E$, and reflects comparisons. Begin as follows.

1. $(A,E,E)$.
2. $(E,XA,XA)$.
3. $(E,XA,H(W))$ with $W$ successively a two-leaf star and paths on four, three and two vertices. Its allowance starts at three.
4. $(E,H(P_2),H(U))$ with $P_2$ the path on two vertices. The allowance for $U$ starts at seven.

Every move after the first has exactly one arm containing $E$ and every arm strictly larger than $A$. Between the last three rows the count containing $XA$ strictly decreases. Within a row cancel the common arms. None enters any suffix image. Type 1 lacks a high arm, type 2 lacks $E$, and type 3 has only one arm containing $E$ and one arm of size $m$.

For the final row let $G_k(V)$ add a root on $k-1$ leaves and $V$. It costs $k+|V|$. Use the following sequence of $U$.

| First allowance | Form | Choices |
|---:|---|---|
| 7 | $G_6(V)$ | A singleton $V$ |
| 8 | $G_5(V)$ | A two-leaf star, then paths from four vertices down to one |
| 13 | $G_4(V)$ | 34 binary combs of size nine |
| 47 | $G_3(V)$ | $2^{21}$ binary combs of size 43 |
| $47+2^{21}$ | Binary combs | $2^{1000}$ of size 2001 |

Maximum degree strictly decreases between rows. Within each $G_k$ row the root must align by degree and the leaves cancel. There are 34 compositions of eight into ones and twos. For the last two rows choose independently between two unary parents and a fork with a leaf for each pair of vertices. This gives the stated counts by reading successive root degrees. Equal-size distinct shapes cannot compare.

Thus the preliminary length exceeds $2^{1000}>B(t+3)$. The copied suffix starts with original allowance $t+1$ and each group buys $B$ more units. The result is strictly longer than the alleged optimum. This excludes all pairs except $E,E$.

### One preliminary play suffices

[StarWarm.actual](TreeThree/StarWarm.lean) also covers both earlier exchanges in [Balance](Balance.md). After the $G_5$ row, replace all remaining rows by [Layers.blocks](TreeThree/Layers.lean) at parameters $1,2,13$ for $U$. The [payload proof](TreeThree/StarWarmPayload.lean) stops before the zero-fork layer. The initial proposal included that layer and would reach a singleton, making $H(U)=A$ and breaking the strict size test. Every preceding $U$ has degree at least five and the combs have degree at most two. This gives more than $2^{1000t}$ moves by [the earlier calculation](Balance.md#funding-the-replay-with-just-two-spare-vertices). Every move has three high arms with at least two strictly larger than $A$, as required in the two earlier arguments. The stronger conditions for the three types hold as well. One can thus dispense with both earlier preliminary constructions.

## The six omissions

After $(A,E,E)$, every eligible shape at cost $t+1$ except those containing that triple is live and affordable. [Insertion](TreeThree/Insertion.lean) forces all live shapes. See [TagPeak.first](TreeThree/TagPeakLayer.lean) and [OpeningSix](TreeThree/OpeningSix.lean), where stars count leaves. Exactly six are omitted. Either extend $A$ by one vertex or extend one copy of $E$. The cost patterns differ and each star has three extensions as in [Balance](Balance.md#splitting-the-two-spare-vertices).

This agrees with the proposed opening at the [two-step cap](Shadow.md) and disagrees with the [three-step cap](Lookahead.md). The argument makes no use of either count. It does not determine the next move. The [formal proof](TreeThree/StarOpening.lean) combines all three exchanges. The [separate cap calculations](Lookahead.md) remain drafts.

[Review and search record](PRIOR_ART.md#the-proposed-star-opening)
