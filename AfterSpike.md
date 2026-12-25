# The second strict pair and the ninth triple

**25 December 2026 UTC.** Consider the first unresolved block in a longest uppercase TREE(3) play. [Lean fixes the first nine triples together](TreeThree/AfterSpikeBridge.lean). The first five have one pattern. The sixth and seventh select one of two sides. The eighth and ninth use that same choice. In particular the ninth tree uses all **844,424,930,131,980 vertices** available on its turn.

The decision comes from comparing **entire continuations**. At one point eight pairs pass all the local tests. We can replace any play starting with one of seven rivals by a longer legal play. This argument has no cap on later sizes or number of turns. The remaining lengths and the exact value of TREE(3) are open. Neither global bound changes here.

## What is forced

Use the conventions of [the first pair](InsideOpening.md). Put $b=2^{48}$ and $d=b-2$. A tip is $\tau$, $P_j$ is an end-rooted path on $j$ vertices, $S_j$ a centred star on $j$ vertices, and $U$ adds a unary parent. Brackets put a root over exactly the indicated children. $D$ does the same and adds enough tips to give the new root $d$ children.

Write $Y=D(P_2)$. Middle trees take $Y$ and miss $S_b$, where taking means receiving a moving-root injective meet-preserving embedding. Their maximum outdegree is $d$. Strict middle trees have size greater than $b$. Trees are monochrome in this game. The two components of a pair are unordered and either matching can give a forbidden comparison. The first pair costs at most $2b+2$ vertices in total, increasing by one per turn.

Set

$$
 B=D(P_2,P_2),\quad I=U(Y),\quad L=D(P_3),\quad K=D(S_3),\quad
 M_0=D(S_4),\quad M_1=D([P_2,P_2]).
$$

The four minimal strict shapes are $B,I,L,K$. The first two pairs of **every** optimum starting with two spare vertices are

$$
 \boxed{(B,B),\qquad (B,M_0).}
$$

Thus the second pair keeps one double elongation and replaces the other by a tree with three tips under one child of the root. These two pairs determine triples eight and nine when joined to the same fixed upper tree from [the two preceding moves](FivePair.md). The Lean pair proofs use $n=b-4$ and carry an extra copy of $S_b$ in every term. Its size $b$ is included in the formal allowances. The double elongation $B$ is called StrictSeeds.spike. The name StarWarm.B denotes $S_b$.

## The exact residual

Call the strict trees taking $B$ the class $Q$ and the strict trees missing it the class $R$. After $(B,B)$ only mixed pairs $Q\times R$ and unordered pairs from $R$ remain. After $(B,M_0)$ the exact remaining domain is

$$
 Q\times\{T\in R:M_0\nleq T\}\quad\cup\quad\operatorname{Sym}^2 R .
$$

Indeed the $B$ slot can only enter the $Q$ slot. Both mixed and unmixed pairs still use the same sequence of turns. The formula makes no assertion that all mixed pairs occur first. [AfterSpike.classify](TreeThree/AfterSpikeRemaining.lean) checks both directions.

Let $h$ be the maximum length in this domain with first allowance $2b+4$. Let $u(s)$ be the maximum for **one** middle tree from allowance $s$, including $Y$. The [first pair length](FivePair.md) now satisfies

$$
 a(2)=2+h+u(b+4+h).
$$

[AfterSpike.firstTwo, after and length](TreeThree/AfterSpikeForced.lean) prove the forced prefix, optimality of the tail at its new start and this formula. Computing $h$ and the [single-tree levels](FanCut.md) remains necessary.

## Forcing the shorter component

[InsideNext.price](TreeThree/InsideNext.lean) gives the two sizes $b+1,b+2$ for the first strict pair after $(B,B)$. Suppose the shorter component is $A\in\{I,L,K\}$ and the other is $C$. Replace this opening $(A,C)$ by $(B,U(A))$, followed by at least $2^{60}$ pairs with both components strictly above $A$ and missing $B$.

[AfterSpike.payload](TreeThree/AfterSpikePayload.lean) supplies small trees taking both three-vertex shapes. It starts with $[\tau,\tau,P_2]$ and $[P_2,P_2]$, followed by combs. The first needs degree three. The second needs two nonleaf children. Neither fits any later comb. [AfterSpikeArms](TreeThree/AfterSpikeArms.lean) turns these into arms above the minimum. For $L$ and $K$, begin with $U(A)$ and continue with grafts of the payloads under $D$. For $I$, use $[Y,\tau]$ and $U^2(Y)$, then the grafts with an extra unary parent. [AfterSpikeSupply](TreeThree/AfterSpikeSupply.lean) holds the first arm fixed and plays the list in the other slot.

For the rest of the old play define $G=[B,C]$. Leave an old pair unchanged if neither component enters $A$ and at least one component misses both $A$ and $B$. Replace every other pair $(T,V)$ by

$$ (A,[G,T,V]). $$

Neither $T$ nor $V$ in a replacement takes $G$. Indeed if one takes $G$, it takes $B$ and $C$. Its partner misses $B$ by the first forced pair and misses $A$ by the discarded opening. The partner cannot enter $A$ either, by minimality. That would be an unchanged pair. Now a match of two packets must align their roots and match the $G$ children. This recovers the original comparison. An unchanged pair cannot fill the $A$ slot. In the other direction its component missing both $A$ and $B$ blocks a match. The inserted prefix likewise cannot enter either kind of replay.

[AfterSpikeBox](TreeThree/AfterSpikeBox.lean), [AfterSpikeChange](TreeThree/AfterSpikeChange.lean) and [AfterSpikeReplay](TreeThree/AfterSpikeReplay.lean) check the comparisons and the surcharge of at most $4b$ per term. The extra $2^{60}$ turns cover this constant and the replay keeps pace. [AfterSpike.common](TreeThree/AfterSpikeFirst.lean) therefore forces $B$ in the shorter slot.

## Eight affordable partners

The larger partner is in $R$ and has size $b+2$. At degree $d$ there can be at most one nonleaf child, else $B$ enters. A full-degree root therefore leaves a four-vertex child. If $Y$ occurs properly, only two vertices above its size are available. This yields the following complete list.

| Root with one four-vertex child | Proper occurrence of $Y$ |
|---|---|
| $M_0=D(S_4)$ | $U(L)$ |
| $D(P_4)$ | $U(K)$ |
| $D(U(S_3))$ | $U^2(Y)$ |
| $D([\tau,P_2])$ | $[Y,\tau]$ |

[AfterSpikeList](TreeThree/AfterSpikeList.lean) exhausts the cases. [AfterSpikeListExact](TreeThree/AfterSpikeListExact.lean) checks that each pair is legal after $(B,B)$ at the second budget and that the eight pairs are mutually incomparable. The local conditions alone leave all eight.

## Replacing seven whole continuations

Let the rival pair be $(B,C)$ with $C\ne M_0$ on the list. Each later mixed pair $(W,T)$ with $W\in Q$ has $T\in R$ missing $C$. We need a code $f_C$ for those $T$ with three properties.

1. Its values are in $R$ and miss both $M_0$ and $M_1$.
2. If one image enters another then the same comparison holds for their sources.
3. The size is at most $4|T|+2b^2$.

[The interface](TreeThree/AfterSpikeSpec.lean) requires reflection only within one fixed rival restriction. The construction of the seven codes is given below.

Replace the opening and start by playing

$$ (B,M_0),\quad (M_0,M_0),\quad (W_1,M_1),\quad (W_2,M_1),\ \ldots $$

[AfterSpike.warmSupply](TreeThree/AfterSpikeWarm.lean) gives more than $3b^2$ terms altogether. The $W_i$ take $B$, strictly exceed it in size and have degree $d$ at their root. They begin with $D(P_2,P_2,P_2)$, then $D(P_3,P_3),D(S_3,S_3),D(P_3,S_3)$, then grafts $D(P_2,V)$ from a long payload sequence. Drop the final payload to exclude any two-vertex payload. Such a payload would give $W_i=B$, breaking the exclusion below.

Now replace each surviving old pair by a mixed pair.

| Old term | New base pair |
|---|---|
| $(W,T)$ with $W\in Q$, $T\in R$ | $([\tau,W],U^3 f_C(T))$ |
| $(T,V)$ with $T,V\in R$ | $([B,T,V],M_1)$ |

Add respectively three, two, one and zero unary parents above the **first** slot to make four copies of each base pair. Within a group the size decreases strictly. Across groups a comparison must match the $B$-taking slots. Any padding can be removed because both first slots branch. For two variable images, cancel the common tip in the first slot and the three unary parents in the second, then use reflection. For two packets the marker $B$ must match itself. The remaining two children recover the old unordered pair. Comparisons between the two forms are impossible. The variable second slot misses $M_1$ and is larger than $M_1$.

Neither of the opening two pairs enters a replay term because the second slot misses both $B$ and $M_0$. Each $W_i$ would have to enter a packet to cause a conflict. Its degree forces it through the padding and below the ternary root. It is too large for $B$, and both other children miss $B$. See [AfterSpikeImage](TreeThree/AfterSpikeImage.lean) and [AfterSpikeBack](TreeThree/AfterSpikeBack.lean).

At old suffix offset $j$ the most expensive copy costs at most

$$4(2b+4+j)+2b^2+8<3b^2+4j.$$

The prefix pays the fixed charge and each group of four moves pays for the next group. The new play is longer even for an empty old suffix. [AfterSpike.fourfold](TreeThree/AfterSpikeFour.lean) and [AfterSpike.defeat](TreeThree/AfterSpikeDefeat.lean) check this for every legal finite continuation.

## The seven codes

**Three grafts.** Stop recursion at the first degree-$d$ vertex of a branch. It has form $D(X)$, allowing $X=\tau$. Replace that whole terminal by $D(V)$. At lower degrees retain the root and code its children, except that a leaf becomes $S_4$.

* For $D(P_4)$, the children of $X$ miss $P_3$ and are stars. For $D(U(S_3))$, they miss $S_3$ and are paths. In each case size orders the allowed children. Write their sizes in any order, padding with zeros to $d$ entries. [AfterSpikeCode](TreeThree/AfterSpikeCode.lean) stores them as runs in a binary comb with $d$ forks. A comparison forces corresponding entries to compare and hence yields a child injection. The increase is $2d$.
* For $D([\tau,P_2])$, the tree $X$ is a unary stem of length $a$ above a star with $k$ children. Otherwise some branching vertex has a nonleaf child. Encode by $U^a[\tau,P_{k+1}]$. [The unique fork](TreeThree/AfterSpikeCodeStem.lean) recovers both run inequalities. The increase is two.

The combs are binary and have no vertex with two nonleaf children. The [terminal codes](TreeThree/AfterSpikeCodeTerminal.lean) therefore miss all three markers. Every coded subtree takes $S_4$. A coded ordinary nonleaf takes $U(S_4)$, which neither a coded terminal nor a coded leaf can take. A terminal entering a lower-degree root must dive. This proves [reflection by recursion](TreeThree/AfterSpikeTree.lean), with a fourfold size bound.

**Adding a parent.** Suppose we have a code on trees missing $P$ and its output misses a marker $G$. For an input missing $U(P)$, each child misses $P$. Divide its children into two groups of at most $d-2$ each, possibly empty. Give each group a root carrying its coded children and one extra child $G$. Join the two groups under a binary root. A group cannot dive into the marker by size or a coded child by avoidance. This forces alignment, matches the markers and recovers an injection of the original children. All new degrees are below $d$. The expense beyond the child codes is $2|G|+3$. See [the groups](TreeThree/AfterSpikeLiftGroup.lean) and [the lift](TreeThree/AfterSpikeLift.lean).

* For $U(L),U(K)$ the terminal branch $X$ of a child code is a star or a path respectively. Use a path of size $|X|+2$ to record its size. This gives a strict terminal even for a tip. It misses $K$, which serves as the marker. See [AfterSpikeShort](TreeThree/AfterSpikeShort.lean).
* For $U^2Y$ first use the identity on trees missing $Y$, with $P=G=Y$. The result misses $K$. Apply the lift again with $P=U(Y),G=K$. The total increase is at most $d(2b+2)+2b+4=2b^2$. See [AfterSpikeDouble](TreeThree/AfterSpikeDouble.lean).
* For $[Y,\tau]$ strip the unary stem. Each child at the remaining root misses $Y$. Use the first lift and restore the stem. Before restoration the code takes $U^2(Y)$ and misses $U^3(Y)$. These depth tests force the stem lengths to compare. Cancel the shared padding and dive through any remaining target padding to recover a comparison of the bodies. See [AfterSpikeSide](TreeThree/AfterSpikeSide.lean).

## Transfer and checks

[AfterSpikeFixed](TreeThree/AfterSpikeFixed.lean) transports both pairs without changing their places in the list. [AfterSpike.allNine and uppercase](TreeThree/AfterSpikeBridge.lean) use one colour choice and one embedding of the block for all positions. Triple nine costs $3b+7$ and the original tree adds five vertices. The two side patterns are known to occur in optimal Three plays. The theorem for the original game is universal over its optima and does not require a separate realization claim for both sides.

The second pair in the replacement prefix, $(M_0,M_0)$, is a device in the proof. A [separate delay argument](Delay.md) now proves it must be the third pair. [Finite regression](tools/after_spike.py) checks 2,155,042 ordered packet comparisons and 22,667 variable code comparisons at degrees four through six. These are small examples of the coding rules. Only the Lean argument establishes the forced move at the actual start.

[Source and reviewer notes](PRIOR_ART.md#the-second-strict-pair) · [Research index](RESEARCH.md) · [Main audit](verification.txt)
