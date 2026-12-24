# Moving one turn past the balanced stars

**Draft, 24 December 2026 UTC.** Start with the [verified thirteen possibilities](Thirteen.md) in the uncapped Three game. The mixed nonstar exclusion here has no Lean proof. It would reduce thirteen to eleven. A [further draft](SecondUpper.md) would reduce eleven to seven. See the [audit and related work](PRIOR_ART.md#eleven-and-seven).

Let $m=281474976710655$, $t=3m+2$ and $d=m-1$. Write $A=S_m$, $E=S_{m+1}$, $Z=S_{m+2}$, with stars indexed by vertices. Let $P_i$ be a path on $i$ vertices, $U$ add a unary parent, $H(T)$ be a root on $m-2$ leaves and $T$, and $G(T)$ a root on $m-1$ leaves and $T$. Put $X=UA$ and $Y=H(P_2)$, the two nonstar extensions of $A$. Let $D_i$ be the full $d$-ary tree of height $i$ in vertices. Here $d$ is the middle-arm ceiling, one above the low-arm cutoff in [Balance](Balance.md). Thus $D_2=A$ and $X,Y$ enter $D_3$. In Lean, full $d$ $i$ denotes $D_{i+1}$.

**Claim.** In every longest play the second move is one of these eleven shapes, written as unordered products.

* $X^3,Y^3$.
* $EX^2,EXY,EY^2$.
* $ACF$ with $C$ either $X$ or $Y$ and $F$ one of $Z,UE,G(P_2)$.

The proof does not rank these candidates. In particular the draft two-increase optimum $X^3$ remains in the list.

## Starting conditions and spare vertices

These opening exclusions now follow from the two [verified delays](Thirteen.md). We keep the smaller direct constructions below for comparison.

Each of the three arms on move two is high, meaning it contains $A$. An upper arm contains $E$. A middle arm contains $A$ and misses $E$. The first move $AE^2$ implies there is at most one upper arm whenever all three arms are high. The second move has cost $t+1$, leaving three vertices beyond $A^3$.

If these are all on one arm, say $A^2B$, use exactly the repeated-minimum replay from [Balance](Balance.md#splitting-the-two-spare-vertices) after discarding **two** moves. A low arm stays raw and both remaining arms get guard $A$. Otherwise all arms avoid $B$ and can be placed under a root beside $B$, accompanied by two copies of $A$. The added fee is now $2m+|B|+1=3m+4$, covered by a preliminary length of $3m+6$ or more, as in [StarOpening](StarOpening.md).

Suppose the surplus distribution is $0,1,2$ and write the proposed second move as $ACF$, with $|C|=m+1$, $|F|=m+2$. If $C,F$ are both middle, they both enter $D_5$ since at most two vertices are outside an occurrence of $A$ in each. Thus two arms of every all-high suffix move avoid $D_5$, since otherwise $C,F$ match using those arms and $A$ takes the third. The third exchange in [StarOpening](StarOpening.md) works with $D_5$ replacing $D_3$, a budget-five code, and $D_{11}$ replacing $D_7$. The same exchange works if $C=E$. In this case $F$ is middle. For every all-high suffix move with one upper arm, reserve it for $E$. The other two arms must both miss $F$ and therefore also $D_5$. All-middle moves in this case use the separate all-middle replay of StarOpening. The bound $d^{12}<2^{576}$ leaves ample room in $2^{600}$ copies. The preliminary play has length exceeding $2^{1000}>2^{600}(t+4)$, enough for the original suffix starting at $t+2$.

Consequently the only unexcluded distributions with an $A$ arm have $C$ middle and $F$ upper, giving the six displayed options. With distribution $1,1,1$, the only candidates still to exclude are $X^2Y$ and $XY^2$.

## Excluding a mixed pair of nonstar extensions with a third nonstar

Put $M,N$ equal to $X,Y$ in either order. Suppose the second move is $M^2N$. A high arm containing neither $M$ nor $N$ and missing $E$ must equal $A$ up to shape. Indeed the occurrence of a vertex with $d$ children has an ancestor, a nontrivial child, or neither. In the first case it yields $X$, the second $Y$, and otherwise the arm is $A$.

Use $F_B(T)$ for a new root on $B,T$. Classify each suffix move once.

1. If an arm is low, keep that arm and apply $F_E$ to both others.
2. When all three are high and there is no upper arm, at least one arm avoids $D_3$. Otherwise $M^2N$ would enter. Choose such an arm $T$. Also use this case if there is just one upper arm and it misses $D_3$, choosing that upper arm for $T$. In either situation the other two arms $V,W$ are middle. Use
   $$(K(T),F_{D_7}(V),F_{D_7}(W)),$$
   where $K$ is the rank code of [StarOpening](StarOpening.md) for $D_3$-avoiders. All three output arms are middle, larger than $A$, and contain $M$.
3. Otherwise one upper arm $W$ contains $D_3$. Let the other two be $T,V$. If one equals $A$ up to shape, call it $T$ and use
   $$(A,F_{D_3}(V),F_E(W)).$$
4. In the remaining case both middle arms strictly exceed $A$. They must both avoid $M$. If one took $M$, the other could take at least one of $M,N$, and $W$ could take the remaining one. Use
   $$(T,V,F_E(W)).$$

In types 3 and 4 put all unary padding on the upper fork. In particular leave the literal $A$ in type 3 unchanged. Each image reflects comparisons within its type. In type 2, the rank-six arm cannot take either guarded arm containing $D_7$. The compiler reflects the chosen arm, and fork cancellation reflects the other two in some order. In types 3 and 4 the unique upper arm must match the unique upper arm, and in type 3 the guarded middle arm is larger than $A$.

For cross comparisons, types 1–4 have two, zero, one and one upper arms, respectively. Type 1 also lacks a high arm. Type 2 cannot enter type 3 by size, or type 4 since all three arms contain $M$. Type 3 cannot enter type 4, because the upper arm is forced and the middle guard contains $M$. Type 4 cannot enter type 3 by size. Hence distinct types are incomparable. In each replay use $2^{600}$ copies with decreasing unary padding on **one guarded fork**, leaving the chosen code and all unguarded arms unchanged. This preserves every comparison argument. The largest marker has size less than $d^7$, so the cost is at most $2^{600}(r+2)$ at old allowance $r$ as before.

### A preliminary play protecting the repeated extension

It suffices that the first move be $AE^2$ and each later preliminary move have one upper arm, two middle arms strictly larger than $A$ and at least one middle arm containing $M$. These conditions exclude all four image types above. In particular type 4 must receive the upper arm in its unique upper slot, leaving no slot for the required $M$.

1. Start with $AE^2$ and then $EM^2$.
2. Use $(E,M,N_i)$ for two distinct one-vertex extensions of $N$ missing $M$ and $E$. If $N=Y$ use $H(P_3)$ and $H(S_3)$. If $N=X$ use $UX$ and $F_A(P_1)$. These cost $t+2$.
3. Use $(G(W),M,N)$ for the first 2,001 moves of a longest weak sequence starting at allowance four. This row starts at index $4$ with total cost $t+|W|$. The $W$ budget is $4+i$ starting at index zero in this row. None of these $W$ is a singleton, since the weak sequence is longer and no tree can follow a singleton. The earlier rows fail by upper count, by two copies of $M$, or because $N_i$ is too large for both middle arms. Within the row the upper arm is forced. The depth-one leaf attachments reflect comparisons of $W$ because these trees have degree less than $m-1$ and common leaves cancel.
4. Use $(E,M'(V),N)$, with $M'(V)=H(V)$ for $M=Y$ and $M'(V)=UH(V)$ for $M=X$. Let $V$ run over $2^{1000}$ distinct binary combs of size 2,001, independently adding a fork with a leaf or two unary parents at each of 1,000 steps. Each triple costs at most $t+2001$. Both middle arms remain middle. The previous row fails since $G(W)$ is strictly larger than $E$ and must take the upper slot. In earlier rows containing $M$, that arm would have to take $M'(V)$, leaving $N$ unable to receive either a second $M$ or $N_i$. Within the last row cancellation and the construction of $H$ reflect comparisons of $V$.

The last row by itself pays the entire starting fee, and each group earns the allowance increase for the next group. This contradicts optimality of the proposed prefix.

### Limit of the method

For $M^3$, a suffix with an upper arm containing $D_3$ and two strictly larger middle arms need only have **one** middle arm avoiding $M$. The other may be arbitrary. Thus the preliminary play protecting one middle $M$ need not miss such a suffix. For $EMN$, the two middle arms can instead both avoid $N$, with no requirement that they miss $M$. Neither case is settled by this exchange.
