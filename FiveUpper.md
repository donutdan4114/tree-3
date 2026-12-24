# Eliminating the entire upper arm

24 December 2026 UTC. [Verified product formula](FivePair.md) with [independent paper review](PRIOR_ART.md#eliminating-the-upper-arm). Use [the marked division](MarkedBlock.md) and [the pair packets](MiddlePairs.md). [Lean verifies the division in I under closure above the least tree and the needed one- and two-unit pair cases](OneCover.md) in the physical upper domains with the stated hypotheses. [Lean also verifies the conclusion of III.a](FourthStar.md) using a shorter exchange. [Part III.b is now verified](FifthStar.md). [III.c and the length calculation](FivePair.md) are verified using just the physical cases. The general scalar result of II remains a draft. No assertion of priority. No improvement of a global TREE(3) bound.

## Result

Use the actual Three game, $m=2^{48}-1$, $d=m-1$, $b=m+1=2^{48}$, $t=3m+2=3b-1$. Outdegree and cost mean number of children and number of vertices respectively. An embedding preserves meets, is injective and may move the root. Trees and the three arms are unordered. An earlier term may never embed into a later term. Add one unit of total allowance per move. All equalities are up to shape.

$A,E,Z$ are the stars of sizes $b-1,b,b+1$. Let $Y$ extend one leaf of $A$ by an edge, so $|Y|=b$. Brackets give a new root with the listed children, $U$ adds a unary parent, $\ell$ is a tip, $P_i$ is the path of size $i$, and $S_i$ is the star of size $i$. Write $\mathcal M$ for trees taking $Y$ and missing $E$. In particular all have maximum outdegree at most $d$.

Let $a(r)$ be the length of an optimal play of unordered pairs in $\mathcal M$ at starting pair allowance $2b+r$. The order on pairs is bijective matching by embeddings. Write $F(r)=r+1+a(r)$.

**Verified formula.** The full product of MarkedBlock.md starting just after $AEE,YYY$ has length
$$
                       F^{\,5}(2)-2.
$$
In every optimal Three history the product consists of the following five individual moves, with middle arms $Y,Y$ in each, followed by five separately optimal rows. For the two compatible choices of shapes $T,R$ take either $(S_3,P)$ or $(P_3,S)$. Thus $R_i$ denotes $P_i$ in the first case and $S_i$ in the second.

| Starting allowance | Distinguished upper tree | Size |
| --- | --- | --- |
| $t+2$ | $Z$ | $b+1$ |
| $t+3$ | $U^2 E$ | $b+2$ |
| $t+4$ | $[E,\ell,\ell]$ | $b+3$ |
| $t+5$ | $[E,T]$ | $b+4$ |
| $t+6$ | $[E,R_4]$ | $b+5$ |

Five applications mean iteration of $F$. The inputs depend on the preceding lengths. The strict part **including** the first $ZYY$ therefore has length $F^4(2)-1$.

The five subsequent upper trees, each held fixed for a whole pair game, are
$$
                [E,R_3],\quad [E,P_2],\quad [E,\ell],\quad U E,\quad E.
$$
Both choices attain the same value [in unrestricted Three](TreeThree/SingleSideAttain.lean). The pair excesses at the starts of these five rows are $r_0=2$ and $r_{j+1}=F(r_j)$ for $0\le j<4$. Indeed $t+7-(b+4)=2b+2$, and the upper size drops by one between rows. The sum $5+\sum_{j=0}^4 a(r_j)$ equals the displayed length. In particular the **strict** product after $ZYY$ and before an upper $E$ has length $F^4(2)-2$.

This removes the optimization over all upper trees and all interleavings. It leaves only the same two-arm function at five scalar inputs. It does not evaluate that function or the later unmarked game. One still needs those results and the other compulsory games for an exact evaluation of TREE(3).

The paper argument below proposes eliminating a natural-number factor at every initial budget. The Lean proof uses just the small pair cases and a separate cut for upper domains with a least element and two covers under the stated hypotheses. The remaining upper branching cases then collapse to finite chains or rays. There is no assumption that a greedy order on shapes maximizes a tree game.

## I. A cut for domains with very small least element

Let $\mathcal W$ consist of upper trees containing $E$ and missing $Y$, possibly subject to further restrictions. Suppose it has a least element $L$ of size $h\in[b,b+3]$. Assume each interval from $L$ to $W\in\mathcal W$ contains a member of $\mathcal W$ at every intermediate size, nested by embedding. In all uses below this follows by interpolation while retaining the lower tree and imposing only upward exclusions or lower constraints already implied by $L$. For an arbitrary interval the image of the lower tree is meet-closed. Add a missing vertex of least depth, retaining the old meet-closed set. Its meets with old vertices either are old or lie higher up and hence are already present. Repeating gives the required chain in the induced rooted orders.

Consider $\mathcal W\times\operatorname{Sym}^2\mathcal M$ with starting cost bound $h+2b+n$. Suppose one of the following holds.

* $n\ge2$ and there is a cover of $L$ of size $h+1$.
* $n=1$ and there are two distinct covers of $L$ of size $h+1$.

Then every longest play splits at its first $L$ into separately optimal blocks of uppers strictly above $L$, then uppers equal to $L$. These assumptions also rule out opening with $L$.

Here and below "cover" only asserts the indicated size, membership and embedding. No enumeration of covers is required in this lemma.

### I.a Replay at $L$

Consider the first $(L,C,D)$ at total allowance $s$, orienting $c=|C|\le |D|=e$. It exists since $(L,Y,Y)$ can always be appended to a play without any $L$. Each subsequent $(W,T,V)$ fails $(C,D)\le(T,V)$ because $L\le W$.

Use exactly the two middle images in MiddlePairs.md, replacing the fixed upper $E$ by $L$. For clarity, let $f$ be WordObstruction.escape at degree $d$. On these $W$ it reflects order, costs at most $d|W|$, and misses $E$ and the tree $B_2$ extending two different leaves of $A$ by one edge each. Set
$$
 G=[C,B_2],\quad G'=[D,B_2],\quad H=U^3G,\qquad |H|=c+b+5.
$$
Produce $d$ copies in order $j=d-1,\ldots,0$.

1. If a middle arm misses $C$, name it $T$, and use $([G,f(W),[G,T]],U^j[H,V])$.
2. Otherwise both miss $D$. Use $(H,U^j[H,[G',f(W),[G',T,V]]])$.

The order-reflection and disjointness arguments in MiddlePairs.md see only the two middle arms. In particular in case 1 exactly one takes $H$ and both are strictly larger, while in case 2 both take $H$ and one equals $H$. Neither admits a pair of two strict extensions of $H$. The earlier upper $W$ is recovered from its code, independently of the new upper $L$. The copies of one source term decrease strictly in cost. The price bound $dq+4s$ for old total cost $q$ can safely be replaced by $dq+4s+3$, since $h\le b+3$ and $b+c+e\le s$. A starting replay allowance $d(s+1)+4s+3$ suffices for the entire old suffix.

### I.b Small $s$

At $s<8b$ discard the whole proposed prefix up to and including $(L,C,D)$. A new high-only play longer than $2^{1000t}-1$ pays for the replay and exceeds the discarded length. When $n\ge2$, fix any cover as upper, one middle as $Y$ and let the other middle start at allowance $b+1$. When $n=1$, first play one cover with $Y,Y$ and then use the other cover in this construction. The distinct equal-size covers are incomparable. No high-only term enters a replay term with upper $L$.

[Lean now verifies the required supply](TreeThree/OneSpare.lean) with [a different initial sequence](PairThreshold.md#a-related-one-tree-construction). Here is the original long sequence in $\mathcal M$ from $b+1$. Write $D(X_1,\ldots,X_j)$ for a root with $d$ children, the indicated trees and $d-j$ further tips. Its size is $m+\sum_i(|X_i|-1)$. Play
$$
 UY,\quad D(P_2,P_2,P_2),\quad D(P_3,P_3),\quad D(P_2,P_2),\quad D(V),\ldots .
$$
Use TreeThree/StarWarmPayload.lean, StarWarm.payload for the successive $V$ from allowance 7. They have size at least 2, miss the 7-child star and form a legal play of length at least $2^{1000t}$. Since $|D(V)|=b-2+|V|$, they fit beginning at $b+5$. Only the displayed $d$-child root can take $Y$. All comparisons between displayed degree-$d$ roots must align there. The number and sizes of the nonleaf children exclude earlier shapes, and every comparison between two final terms reflects to the variable trees. This establishes the supply.

### I.c Large $s$

At $s\ge8b$, suppose some later term with upper strictly above $L$ costs more than $s$. Keep the old prefix before the first $L$. Interpolate from that large later term down to $(L',Y,Y)$ where $L'$ is a cover of size $h+1$ below its upper. All intermediates are high and in the domain. Insert the terms at descending costs $s,\ldots,h+2b+1$. Transitivity protects them from the retained prefix. The new allowance is $2s-h-2b$.

Insert fillers $(L,U^{i+1}H,U^{j+1}H)$, $0\le i\le j$. They compare precisely by sorted coordinates and are excluded from every replay by I.a. The base price $h+2|H|+2\le s+2b+12$ leaves initial coordinate allowance at least $s-h-4b-12\ge s/4$. Play 60 rows with $i=59,58,\ldots,0$. In each row count $j$ down from the current coordinate allowance minus $i$ to $i$. The row following $u$ fillers contributes at least $s/8+u$ moves, by the actual size of $s$. The 60 rows therefore contribute at least $(2^{60}-1)s/8$, more than $d(s+1)+4s+3$. Replay I.a gives a strict improvement. This rules out any costly high survivor.

All later high terms are now affordable already at the cut. Move them forward in their old order. No high term enters any low term. If even one moved, insert $(L,UC,D)$ immediately before the delayed $(L,C,D)$. It fits, cannot enter a later low since the original low could then enter it, and has greater cost than the original low. This would be a strict gain. Hence there are no such late high terms. The separate optima follow by replacement and concatenation, as in TrioCutOpt.cut. This proves I.

## II. Eliminating a chain factor at every budget

For either $k=1$ or $k=2$, use tuples $(i,X)$ with $i\ge0$ and $X$ an unordered $k$-tuple in $\mathcal M$. Order by $i\le i'$ and tuple matching. Price is $i+\sum|X_j|$. Start at $kb+n$. We may impose a cap on $i$ as long as it is at least $n$.

**Claim.** Every optimum consists of complete rows $i=n,n-1,\ldots,0$, each independently optimal at its successive allowance. Put $a_k(r)$ for the length on the tuple alone at $kb+r$, so $a_2=a$. The next normalized allowance $D_k(n)=n+\text{length}$ is exactly
$$
 D_k(0)=1,\qquad D_k(n+1)=D_k(n)+1+a_k(D_k(n)+1).
$$
In particular later budget growth never makes any extra levels above the initial $n$ useful. This holds for arbitrary $n$, including much larger inputs than arise in the upper reduction.

Prove the split $i>0$ followed by $i=0$. Once it holds, subtract 1 from every high index and from the high starting allowance, and apply induction. The cap drops by 1 as well. The case $n=0$ consists just of the minimum. Separate optimality and the recurrence then follow. For $k=2$, $n\ge2$ and small physical upper offsets the proof of I already suffices. The following proof works for both tuple lengths without any upper-tree coding.

### II.a A constant-cost replay of the index

Let $s$ now denote allowance in this normalized game at the first zero. In the single case the term is $(0,C)$, in the pair case $(0,C,D)$ with $c=|C|\le e=|D|$. Subsequent terms have cost $q$. Output zero-index images as follows.

* Single, old $(i,T)$ with $T$ missing $C$. Use $[U^i C,T]$.
* Pair, one arm $T$ misses $C$. Put $R=[C,\ell,\ell]$. Use $([U^i C,T],[R,V])$.
* Pair, both arms take $C$ and hence miss $D$. Use $(R,[R,[U^i D,T,V]])$.

Each image costs at most $q+2s+8$. Indeed the increases are $c+1$, $2c+5$, $2c+e+8$ respectively.

For a comparison $[U^i C,T_1,\ldots,T_a]\le[U^j C,T'_1,\ldots,T'_a]$ with all target $T'_r$ missing $C$, the roots must align. A dive into a variable is excluded by $C$, and into the unary stem by branching then size. Only the padded child can receive $C$. Comparison gives $i\le j$ by size and matches the remaining tuple. The same argument works for $D$. In the first pair case $[U^i C,T]$ misses $R$ by the root arity, the unary-stem argument and absence of $C$ from $T$, but its size exceeds $|R|$. The other arm takes and strictly exceeds $R$. Both arms of the second pair case take $R$ and one is $R$. Thus no cross comparisons occur. Within each case cancel the common $R$ where needed. For $[R,V]\le[R,V']$ the source cannot enter $R$ by size, entering $V'$ suffices directly, and aligned roots permit ordinary cancellation. This proves reflection in full. A replay allowance of $3s+9$ suffices.

### II.b The split except the first zero at $n=1$

If $n\ge2$ and $s<6b$, discard through the first zero and replace with the supply in I.b at index 1, with $k-1$ other arms $Y$. Its length exceeds $3s+9$ and pays for II.a. If $s\ge6b$ and there is a later positive term costing more than $s$, retain the prefix before the first zero. Prune that later term down to $(1,Y,\ldots,Y)$ and insert at decreasing costs $s,\ldots,kb+1$. The allowance is now $2s-kb$.

For $1\le i\le j\le\lfloor s/8\rfloor$, insert zero-index terms with middle arms
$$
 [C,P_i,P_j]\quad (k=1),\qquad
 (U^iR,U^jR)\quad (k=2).
$$
Use decreasing total size and arbitrary tie order. For singles the costs are at most $s+1+s/4$, and for pairs at most $s+6+s/4$. They fit from the start of the fillers. They are distinct shapes by the sorted sizes, since $C$ is branching somewhere and cannot be a path. Equal-size comparisons require equal shapes. No single filler enters its replay image by the same arity and dive argument as for $R$. Neither pair image admits two strict extensions of $R$. The number of fillers is at least $s^2/200>3s+9$. This pays for the whole replay, contradicting optimality. The move-forward and unary-extension argument of I.c now proves the split.

At $n=1$ a positive first term must be $(1,Y,\ldots,Y)$ and excludes all subsequent positive terms. It remains to rule out opening at zero.

### II.c The one-unit edge case

For the two middle trees and small upper domains used in III, [a uniform Lean proof](OneCover.md#why-the-upper-must-change-first) now avoids the four-way classification below. The original argument also proposes a result with a single middle tree.

An opening at zero is either the minimum, immediately suboptimal, or $(0,C,Y^{k-1})$ where $|C|=b+1$. Here and below $Y^{k-1}$ means the remaining $k-1$ arms. Every later arm misses $C$. There are precisely four possible shapes for $C$:
$$
 UY,\qquad D(P_2,P_2),\qquad D(P_3),\qquad D(S_3).
$$
Indeed a proper descendant receiving $Y$ uses the entire spare unit above it, giving $UY$. Otherwise the root has degree exactly $d$, with total child excess over tips equal to 2.

If $C=UY$, each later arm has a copy of $Y$ rooted only at its root. Replace the first term by $(1,Y^k)$, then insert $(0,[Y,\ell],Y^{k-1})$ at allowance $kb+2$. Map each later term to index zero by adding its old index $i$ as unary parents on any one arm. The unique possible depth of a rooted $Y$ is now the pad length in each arm. A comparison of padded arms implies pad-length inequality and comparison of the original arms, since the source core must enter the target at that unique depth. The maximum pad length recovers $i$. No padded arm takes $[Y,\ell]$, since every proper ancestor of the only possible $Y$ root is unary. Costs are unchanged, yielding a strict gain.

For each other $C$, again open with $(1,Y^k)$. Replay every old subsequent term at index zero with one arm $[U^i C,T_1,\ldots,T_k]$ and $k-1$ arms $Y$. Reflection follows from II.a, and each cost increases by at most $kb+2$. To pay for this, first insert more than $20b$ zero-index terms with one arm of root degree $d$ strictly extending $C$, all other arms $Y$. Such an arm cannot enter a replay packet. Its root has too many children, the variables miss $C$, and the unary stem ends in $C$ itself, too small. The single varying arm starts at $b+2$.

* For $C=D(P_2,P_2)$ use $D(P_2,P_2,P_2),D(P_3,P_3),D(S_3,S_3),D(P_3,S_3)$, then $D(P_2,V)$ starting at $b+6$ with variable cost allowance 7. Use StarWarm.payload, dropping a possible term of size 2. Such a term would have to be last because $P_2$ embeds into every nonleaf. The first four shapes are legal in that order and cannot enter later ones, by counting nonleaf children, then children of size at least three.
* For $C=D(T)$ with $T=P_3$ or $S_3$, use $D(T,P_2)$, then $D(V)$ starting at $b+3$ with variable allowance 5. Take $V=[\ell,\ell,P_2]$ at 5 and $[P_2,S_3]$ at 6. Follow these by the binary combs of Layers.blocks 1 2 7 from allowance 7, removing $S_3$ itself if present. All have at least one fork, so $S_3$ could occur only last. The combs miss the first variable by arity and the second by lack of a vertex with two nonleaf children. After removal all variables strictly extend either choice of $T$. This supply is long enough since $\operatorname{step}(2,7)=\operatorname{ack}(4,1)+5=65538$ and $\operatorname{step}(1,65538)=2^{65537}$. Thus the comb list before removal has length $2^{65537}-7$ by Layers.run and Bound.ack_three/four.

The roots in the displayed $D$ comparisons align as in I.b, because no variable has large degree. The extra terms therefore give a strict improvement. This completes the one-unit case and proves II.

## III. The upper domain collapses to chains

By MarkedCut.product and MarkedCut.order the product starts at $t+2=3b+1$ with upper containing $E$ and missing $Y$. Its least upper is $E$, with covers $Z$ and $UE$. Apply I, or the second cut of MiddlePairs.md, to set aside the terminal $E$ row. The initial $ZYY$ is the [proved third move](ThirdStar.md) of Three. To apply that theorem to any product optimum, substitute it into an optimal Three play between $AEE,YYY$ and the unmarked remainder. Product membership prevents either initial term entering it. Every product term is fully marked, so cannot enter the unmarked remainder. The length and subsequent allowances are unchanged. The rest of the strict part is optimal for the remaining strict uppers after removing $Z$ and its upset. Indeed the suffix can be replaced by any legal play of that residual while preserving the fixed first move. Conversely, since optimal plays exist and start this way, any equally long maximizing suffix attains the same optimum.

### III.a After $Z$

[UpperSteps.stages](TreeThree/UpperStepsFourth.lean) proves this step directly for every actual optimal Three play, using the verified decomposition. [A shorter replacement](FourthStar.md#why-branching-loses-a-turn) suffices for the contradiction below.

Every occurrence of $E$ is a terminal star. A vertex with at least $d+1$ children cannot have more than $d+1$ by exclusion of $Z$, or have a nonleaf child by exclusion of $Y$. Its $d+1$ children are therefore all tips. Since the upper strictly exceeds $E$, every such upper takes $UE$. There is precisely one spare unit at $t+3$ over $(UE,Y,Y)$. The covers of $UE$ in this domain are $U^2E$ and $[E,\ell]$, by the position of the spare vertex outside a terminal star. I rules out an upper $UE$ first, so one of these covers occurs with $Y,Y$.

If $[E,\ell]$ comes first, every surviving upper consists of a unary chain above a single $E$. Indeed any branching ancestor of an $E$ would admit $[E,\ell]$. Write the upper $U^{i+1}E$. The remaining normalized product is II with $k=2,n=2$. It must start with $i=2$ and $Y,Y$, and then use only $i\le1$.

There is a strictly longer replacement. Play $U^2E$ first, then $[E,\ell,\ell]$, each with $Y,Y$. Insert four moves with uppers $[E,Q]$ for $Q=S_3,P_4,P_3,P_2$ in order, also with $Y,Y$. At this point put the old $i=1$ terms on upper $[E,\ell]$ and $i=0$ terms on $UE$, leaving the middle arms untouched. The two old initial terms have been replaced by six. The successive new upper sizes fit their allowances. All terms after $U^2E$ have their only $E$ at depth one, and the three-child root cannot enter a later binary or unary root or dive below it. Among $[E,Q]$ comparisons the side must enter the side, and the displayed sequence of sides is bad. The two final representatives compare exactly as their indices do, and their costs are unchanged. This refutes the proposed first cover $[E,\ell]$.

### III.b The forest

[Lean verifies this step](TreeThree/SideStepsFifth.lean). The [shorter exchange](FifthStar.md#why-the-edge-loses) omits the path of size four and gains one move.

After $U^2E$ every $E$ has depth one, so an upper is a new root over one $E$ and a side forest. There are at most $d-2$ side trees because the root cannot have $d$ children alongside a nonleaf child. Side trees miss $Y$ and $Z$ and can contain $E$ only by being exactly $E$. These conditions suffice. Two such uppers compare by matching the side forest into the target side forest. A dive cannot receive $UE$. At aligned roots cancel the common $E$ child, using transitivity if its image and preimage are different slots.

At $t+4$ the side allowance above $Y,Y$ is 2. Apply I with least $UE$ and $n=2$ to set aside the empty forest row. Apply I again to the nonempty forests with least $[E,\ell]$, $n=1$ and the two covers given by the forests $\{\ell,\ell\}$ and $\{P_2\}$. This sets aside the one-tip row. The remaining high part starts with precisely one of the two covers and $Y,Y$.

If the first side forest is $\{P_2\}$ then only tips survive. There must be at least two of them in the high part. Subtract the base two tips. This is II with $k=2,n=1$ and index cap $d-4$. Thus the next move has three tips and $Y,Y$, followed only by the two-tip row. Replace this opening pair of moves by the side forests
$$
      \{\ell,\ell\},\qquad\{S_3\},\qquad\{P_4\},\qquad\{P_3\}
$$
with $Y,Y$, then carry the two-tip row over to $\{P_2\}$ without any price change. This gains two terms. The new sequence is bad by forest matching and the same weak path argument as above. Thus the two-tip opening is compulsory here.

### III.c The single side

[Lean verifies this step](TreeThree/SingleSideSplit.lean). The last minimum has size $b+4$, beyond the range of I. [OneCover.row](TreeThree/OneCoverRow.lean) suffices directly at $t+6\le8b$. The [two patterns and their transfer](FivePair.md) avoid any assumption that the full path and star classes have the same order type.

After $\{\ell,\ell\}$ only a single side of size at least 2 remains in the high part. At $t+5$ its minimum $P_2$ gives upper size $b+3$. There is one spare unit over the minimum and the two covers are precisely $S_3,P_3$ in the side slot. Apply I with $n=1$ to set aside the $P_2$ row. One of the two covers must now be played with $Y,Y$.

A fork $S_3$ leaves only paths, and a path $P_3$ leaves only stars. In the latter case the stars have size at most $b$ by exclusion of $Z$. In either case the remaining high side has sizes $3,4,\ldots$, with or without the indicated cap. Matching is exactly size comparison. At $t+6$ the side allowance over $Y,Y$ is 4. Subtract 3 from the side sizes and apply II with $k=2,n=1$. There is one term of side size 4 with $Y,Y$, and a whole pair row of side size 3. This row has identical starting allowance and length for both choices of the preceding cover. The separated rows with side $P_2$, then tip, then no side, then upper $E$ complete the proof of the formula. The two choices are both achievable since all the later rows in one choice can be carried over to the other at unchanged sizes and comparison rules.

## IV. Checks and failed shortcuts

As an independently evaluable restricted case, freeze the two middle arms to $Y,Y$. Starting just after $Z$ with strict uppers costs at most $b+2$, and the exact length is **8**. If the first upper is $[E,\ell]$, only the three unary lengths from 3 down to 1 are available, giving 4 in all. If it is $U^2E$, the next forest has cost at most 2. A single $P_2$ leaves at most three tips, two, one, none, giving 6 in all. Two tips leave a single side starting at cost 3, whose optimum length is 5 before the empty forest. Indeed $S_3$ gives a path countdown from size 4, and $P_3$ a star countdown from size 4. Smaller moves only shorten each of these cases. This gives 8 in total in two ways. The frozen case alone does not justify projecting the mixed game to these same upper choices.

Run the [finite checks](tools/five_upper.py) from the repository root with Python 3.10 or later.

    python3 -B tools/five_upper.py

* For $d=4,5,6$, it enumerates strict upper and middle shapes through $b+3$ and checks the stated minima, covers, and unary residual. For each degree it tests 21,240 pair replay comparisons of II.a, 4,563 single comparisons and 3,600 comparisons for II.c at indices 0 through 2. The basic pair pools use arms through $b+1$ and single variables through $b+2$. These are local order tests only.
* For $d=7,8,9$ it enumerates all strict upper trees through $b+9$ by replacing a tip by $E$. There cannot be two such stars under that size bound. It checks each of the forest and chain residuals used above. Exhaustive traversal finds 51 maximal plays per degree in the frozen game, of which two are optimal of length 8, and no play reaches the ninth move. This establishes those finite cases independently of the large-degree exchanges.

A pure order argument for II that sorts any product with a chain is false for **every** optimizer. For two ordinary natural-number coordinates with sum allowance 1, the length-four bad play $(0,1),(2,0),(1,0),(0,0)$ starts at index zero. It is optimal since the first nonminimal choice kills either positive second coordinates or positive first coordinates, leaving a single chain from 2. Thus the long middle supply and the one-unit analysis matter. Likewise an estimate based only on the number of omitted shapes per degree, as in the earlier shadow and Macaulay investigations, does not show these rows are compulsory in a growing game.

## Verification priorities

1. [The five-row reduction](FivePair.md) is verified. The outstanding question here is evaluation of the resulting lengths.
2. For the general scalar statement of II beyond this application, the single-middle case and arbitrary initial budgets remain to be verified.
3. Evaluate the still unknown $a(r)$. The particularly small first input is $r=2$. The [sharper division](PairThreshold.md) now applies at that input. The strictly larger pair game remains open. This work does not replace an evaluation by an unevaluated search or claim a global solution.
