# A forced third pair and a long delay

[The next three positions and a full split](Sector.md) are now checked. The letters $A,T$ there refer to the fourth and sixth partners. The cutoff below uses $A$ for an arbitrary small free component.

**25 December 2026 UTC.** At turn 844,424,930,131,981 of every longest TREE(3) sequence, two of the three variable trees are identical up to shape. Each has a single active branch which ends in three tips. On the next turn one tree switches back to a double elongation. The size and two exclusions for its partner are compulsory. [Lean identifies all eleven positions in the same frame](TreeThree/DelayBridge.lean). There are two preceding patterns and the partner at the eleventh position is unresolved.

The proof rules out a family of small components throughout at least $2^{844424930131966998}$ turns in the first strict pair game. The claim concerns **which components can occur**. Neither global estimate changes.

## What remains to evaluate

Follow [AfterSpike.md](AfterSpike.md) with $b=2^{48}$, $d=b-2$, $t=3b-1=844424930131967$. A root with $d$ children padded with tips is written $D$. A path on $i$ vertices is $P_i$ and a star on $i$ vertices centred at the root is $S_i$. Put

$$
 Y=D(P_2),\qquad B=D(P_2,P_2),\qquad M=D(S_4).
$$

A strict component is a monochrome tree of size greater than $b$, with outdegree at most $d$ everywhere, receiving $Y$. Embeddings preserve meets, are injective and can move the root. Say a strict component is **free** if it receives neither $B$ nor $M$. Compare unordered pairs by either matching, bounding the sum of the two sizes inclusively and increasing that allowance by one each turn. An earlier pair cannot enter any later pair.

The first four pairs of a longest play starting at $2b+2$ have the form

$$
 (B,B),\qquad (B,M),\qquad (M,M),\qquad (B,V),
 \quad V\text{ free},\quad |V|=b+4.
$$

The first three exhaust the unordered pairs on $B,M$. Consequently the remaining domain consists of **all pairs with at least one free component**. Both directions are [checked in Lean](TreeThree/DelayFirst.lean). If $g$ is its longest length from $2b+5$ and $u(s)$ the single-middle-tree length including $Y$, the first pair row satisfies

$$
 a(2)=3+g+u(b+5+g).
$$

See [delayStart and delayLength](TreeThree/DelayMain.lean). The formal game carries an extra fixed star of size $b$ and uses $n=b-4$. Thus the allowance used by Lean after two pairs is $3b+4$. [The transfer to the actual row](TreeThree/DelayBridgeFixed.lean) restores the fixed tree selected by the preceding side choice. The original turn numbers also include the five vertices of the coloured context. Computing $g$ and the single-tree lengths remains open.

## The cutoff

Consider an optimum after the first two pairs. Its permitted pairs have either two components missing $B$, or one receiving $B$ and the other free. Write $Z=2^{1000t}$. For each free $A$ with $|A|\le b+3$, let

$$
 U_A=\{X:B\le X\text{ or }M\le X\text{ or }A<X\},
 \qquad H_A=\{(T,V)\text{ permitted}: T,V\in U_A\}.
$$

Here strict order means embedding with strictly larger size. Membership in $H_A$ passes to every permitted larger pair. [The cutoff theorem](TreeThree/DelayCut.lean) gives three facts.

* The first occurrence of $A$ exists and spends the full allowance. No earlier component enters $A$.
* If $j$ pairs precede it, counting from the restart at $2b+4$, then $Z\le 2j+3b+7$. In particular $j\ge Z/4$.
* Every played pair in $H_A$ occurs before it. We do not assume that those pairs occupy consecutive turns.

For instance $(B,A)$ fits at the restart. [Initial membership](TreeThree/DelayHigh.lean) makes this particular pair compulsory somewhere. For a smaller free $D<A$, the same pair lies in $H_D$. Thus the first $A$ precedes the first $D$. During the first $Z/4$ turns every free component has size at least $b+4$. At $2b+4$ even its cheapest partner costs too much. Without any free component the only permitted pair that fits is $(M,M)$. At the next allowance a free component is required, leaving exactly $b+1$ for its partner. The partner must receive $B$ and is therefore $B$ itself.

## Keeping the entire continuation

Induct on the size of $A$. By the preceding argument at smaller components, the first pair with a component entering $A$ is $y=(A,C)$ up to shape. Let $s$ denote its **formal** allowance including the fixed star. Stop just before the first subsequent pair with a component strictly below $A$, or at the end. At such a stop with $D<A$, the induction excludes $H_D$ from that point on. This rules out both $H_A$ and every later target of a pair $(A,W)$ with $B\le W$.

Delete $y$. Until the stop put $G=[B,C]$, brackets indicating a fresh root over precisely the displayed children. Change each later pair $(T,V)$ into

$$
 (A,[G,T,V])
$$

unless one component already receives $G$. In that case keep the pair. Its other component must be free and miss $A$, since otherwise $y$ would enter the pair. That component also cannot enter $A$ before the stop. The unchanged pair can neither enter nor receive a changed pair. All changed pairs are permitted and outside $H_A$. Their comparisons match the guard and recover the original comparison. The whole old prefix misses the $A$ slot. See [the exception](TreeThree/DelayBox.lean), [comparison](TreeThree/DelayShift.lean) and [replay](TreeThree/DelayReplay.lean). The first replay allowance needed is at most $2s+4$, after which unit growth suffices.

[The supply](TreeThree/DelaySupply.lean) has at least $Z$ terms in $H_A$ from $3b+4$. Its variable trees receive $B$ and begin at size allowance $b+2$. For $|A|=b+1$ pair them with the unary extension of $A$. For $|A|=b+2$ start with $B$ paired with that extension, then use [a different free extension](TreeThree/DelaySupplyArms.lean) alongside the variable trees. At $b+3$ prepend $(M,M)$ as well. Equal sizes and distinct root degrees distinguish the two extensions. If the supply could pay $2s+4$ by replacing the entire prefix through $y$, we could follow it with the replay, gaining length. This proves [the numerical inequality](TreeThree/DelayPay.lean).

If a later $H_A$ term costs more than $s$, keep the old prefix before $y$. [Trim that later term](TreeThree/DelayTrim.lean) while retaining a witness for membership in $U_A$ in each arm. Use the resulting pairs in descending sizes from $s$. They take the allowance to at least $2s-4(b+4)$. The prefix misses all trims because they enter the original later term. Next insert [four times $s$ pairs](TreeThree/DelayFill.lean) with one component $A$. Their other components have unary stems above a root of degree 4 through 11 with a guarded child. Decrease degree first, then stem length within each degree. The branching root cannot align with the ternary replay root and cannot dive into its children. The trims and these extra pairs pay for the replay, [contradicting maximality](TreeThree/DelayCost.lean).

Thus all later high terms fit at $s$. If any existed, moving them ahead would allow insertion of $(A,U(C))$ just before $y$, where $U$ adds a unary parent. Slack at $y$ would allow the same insertion immediately. [The formal proof](TreeThree/DelayMove.lean) applies the profile insertion criterion to cover both cases.

## Finite cross-check

[The layer checker](tools/delay.py) represents tip multiplicities by integers. It grows the four layers above $Y$ by adding a parent or a tip at any vertex, the inverse of contracting an extra unary vertex or deleting an extra leaf from a meet-closed copy. It tests both matchings, allowing the root to descend.

| Extra vertices above $b$ | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: |
| Strict shapes | 4 | 12 | 37 | 108 |
| Free shapes | 3 | 7 | 18 | 46 |

At $b=7,9,12,2^{48}$ the same counts occur. At the actual start this gives 28 delayed shapes and 46 local choices of $V$. Of the 968 permitted pairs through $2b+5$, 51 survive the size restriction. Only one fits at $2b+4$, and its exclusion leaves exactly the 46 choices above. These counts are Python results. They do not decide which choices lead to an optimum. [Source and review notes](PRIOR_ART.md#the-third-strict-pair-and-the-delay) cover both the universal theorem and the local enumeration.
