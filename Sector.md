# Two consecutive optimal games after six strict pairs

**25 December 2026 UTC.** The first strict pair game in every longest TREE(3) play now has a [seven-pair opening](TreeThree/SectorMain.lean) with two unresolved trees $A,T$. Three more positions are linked to the same earlier choices. More importantly for the length, **the entire game after pair six splits into two consecutive games**. Both must run for their own maximum number of turns at the allowance each inherits. [The length theorem](TreeThree/SectorLength.lean) maximizes their combined length over the possible choices of $A,T$.

The maximum in that formula is unevaluated. The exact value of TREE(3) and both regional lengths are still open. This proof leaves both global bounds unchanged.

[The next pair and the last row](Terminal.md) give a further exact reduction of the first regional length.

## The seven pairs

Use the [delay theorem's conventions](Delay.md). Write $b=2^{48}$, $d=b-2$, $t=3b-1$, $Z=2^{1000t}$. A pair consists of two unordered monochrome trees. The order is injective meet-preserving embedding with moving roots and either matching of the two components. Each component is strict. It has more than $b$ vertices, has outdegree at most $d$ everywhere, and receives $Y=D(P_2)$. Here $P_i,S_i$ are a path and a root-centred star on $i$ vertices and $D$ adds a root padded with tips to have $d$ children. Put

$$ B=D(P_2,P_2),\qquad M=D(S_4). $$

A free component misses both $B$ and $M$. Write $X\le V$ when $X$ enters $V$. Two components are identified if each enters the other. A previously played pair cannot enter a subsequent one. The sum of component sizes starts at most $2b+2$, with one extra vertex allowed per turn.

| Position in the first Three block | Original turn | Allowance for the pair | Compulsory form |
| ---: | ---: | ---: | --- |
| 8 | 844,424,930,131,979 | $2b+2$ | $(B,B)$ |
| 9 | 844,424,930,131,980 | $2b+3$ | $(B,M)$ |
| 10 | 844,424,930,131,981 | $2b+4$ | $(M,M)$ |
| 11 | 844,424,930,131,982 | $2b+5$ | $(B,A)$ |
| 12 | 844,424,930,131,983 | $2b+6$ | $(M,A)$ |
| 13 | 844,424,930,131,984 | $2b+7$ | $(B,T)$ |
| 14 | 844,424,930,131,985 | $2b+8$ | $(A,A)$ |

Here $A,T$ are free, $|A|=b+4$, $|T|=b+6$ and $A\nleq T$. We call such a choice compatible. In particular the partner from position eleven must return at position twelve and twice at position fourteen. Every displayed pair spends its full allowance.

[The transfer](TreeThree/SectorBridgeFixed.lean) puts the fixed third component back. It has size $b+4$. The coloured context contributes another five vertices. [One statement in Lean](TreeThree/SectorBridge.lean) covers positions 1–14 with the same colour frame and side choice. The Lean pair game uses $n=b-4$ and includes a fixed star of size $b$ in its prices. Add $b$ to the pair allowances in this note when reading that code.

## The length reduction

After six moves delete every pair receiving any of those six. Call the resulting domain $\mathcal R$. Define $S$ to consist of all strict components receiving at least one of $B,M,A,T$.

* In the **first game** $H$, both components are in $S$ and the pair is permitted in $\mathcal R$. No component here receives $B$, since all four generators have already appeared opposite $B$. Each permitted pair in this game receives at least one of $(A,A),(M,T),(A,T),(T,T)$.
* In the **second game** $L$, at least one component is outside $S$. All such pairs are permitted. Nothing in $H$ enters anything in $L$.

Let $P(C,s)$ be the longest play on $C$ with first pair allowance $s$. For each compatible choice put

$$
 h=P(H,2b+8), \quad l=P(L,2b+8+h).
$$

[The full split](TreeThree/SectorOpen.lean) applies even when the six pairs are prescribed. Every optimum of $\mathcal R$ from $2b+8$ plays a longest $H$ game and then a longest $L$ game. Conversely any two legal plays at linked starts can be joined. Starting with the permitted fourth, fifth and sixth pairs gives a legal continuation after the three fixed pairs.

As a result, if $m$ is the largest $h+l$ across compatible choices and $u(s)$ is the earlier [single-middle-tree length](FanCut.md), then

$$
 a(2)=6+m+u(b+8+m).
$$

[The formal statement](TreeThree/SectorLength.lean) gives an attaining choice, separate maximum certificates for its two games and a greatest total over every pair of linked legal plays. The second game's allowance depends on the actual length of the first. The proof of the split rules out interleaving in an optimum. It does not assert that every permitted pair in $H$ gets played.

## Why a whole game comes first

For the moment assume a legal supply of at least $Z$ terms in $H$ at the start of $\mathcal R$. The supply is given below.

Suppose a low pair occurs before the last high pair. Choose a component $C$ of minimum size among all components outside $S$ before that last high pair. Let $y=(C,V)$ be its first occurrence at formal allowance $s$. No earlier component enters $C$. No strict predecessor of $C$ can occur through the last high pair, since such a predecessor would also be outside $S$ and smaller.

Delete $y$. Up to and including the last high pair, change every subsequent pair $(X,Y)$ to

$$
 (C,[G,X,Y]), \qquad G=[B,V],
$$

unless one component already receives $G$. Brackets put a fresh root over the displayed children.

1. The exception has an arm receiving $B$. Its partner is outside $S$ and misses $C$ by the earlier $y$. Neither arm enters $C$. Thus this pair is low and cannot enter a changed pair.
2. Every changed pair **receives the removed pair**. It cannot enter any unchanged later pair, even in the unrestricted tail after the last high. This lets us end the translation without controlling which smaller components appear later.
3. A comparison of two images has to match the $C$ slots because $C$ misses $B$. The packet cannot dive into $G$ by size or into either variable by the guard exclusion. Alignment matches $G$ to itself and recovers an old comparison.

This keeps one new move per old move after $y$, all low. The first replay allowance needed is at most $2s+4$. Later allowances increase at the same rate. See [the comparison proof](TreeThree/SectorMoved.lean) and [the replay](TreeThree/SectorReplay.lean).

If $s$ is small enough, replace the entire prefix through $y$ by the supply, then replay. This would be longer, so $s\ge 20(b+4)$. Now suppose some later high pair costs more than $s$. Keep the prefix before $y$, then [trim the high pair](TreeThree/SectorTrim.lean), preserving one generator in each component. Each witness costs at most $b+6$, independent of the size of $C$. Use descending prices from $s$ down to the witness pair. These moves pass the old prefix test because each enters the original later high pair.

This pays for [an extra $4s$ pairs](TreeThree/DelayFill.lean) with $C$ and a guarded tree of branching degree 4 through 11 under a unary stem. Each receives $y$. None enters a changed pair, since its branching root cannot align at a ternary root or dive into any of the three children. No trim enters the fillers or the replay, which are all low. We can now [pay the full surcharge](TreeThree/SectorCharge.lean) and gain length, a contradiction.

Hence every later high pair fits at allowance $s$. Move them in order before $y$. The resulting space allows $(C,U(V))$ immediately before $y$, where $U$ adds a unary parent. No prefix or moved term enters its $C$ slot. It receives $y$ strictly and cannot enter any later term. This contradicts maximality. [Lean uses the insertion criterion](TreeThree/SectorCost.lean) for this step.

[The formal induction](TreeThree/SectorLimit.lean) takes the first arm below or equal to each outside component. An earlier proper predecessor transfers its cutoff to the current component. A later one ends the translation because the induction hypothesis already excludes every subsequent high pair. This handles the minimum-size choice without selecting a last high explicitly. [Sector.phase](TreeThree/SectorPhase.lean) then uses the fixed class $H$ and [separate optimality](TreeThree/SectorSplit.lean).

## The shared supply and the seventh pair

[SectorVars](TreeThree/SectorVars.lean) supplies at least $Z$ trees $V_i$ from $b+3$. Each receives $M$, misses $B$, strictly exceeds $M$ in size and has root degree $d$. The six initial active children of $D$ are

$$
 U(S_4),\quad S_6,\quad S_5,\quad [P_3,P_2,\ell],\quad [S_3,P_2,\ell],\quad [P_2,P_2,\ell],
$$

where $\ell$ is a tip. The later ones have two tips and one binary payload. The payloads use [the earlier construction with two successive fork counts](TreeThree/Layers.lean). The supply in $H$ is $(A,A)$ followed by $(T,V_i)$. Each variable pair receives $(M,T)$ and misses the first pair because $T$ misses $A$.

Only $(A,A)$ and $(M,T)$ can fit at $2b+8$ within $H$. Suppose the latter wins. All later components in $H$ must then miss $M$, since a component taking $M$ requires a partner taking $T$. Replace the rival opening by the supply and translate every later pair $(X,Y)$ to $(T,[M,X,Y])$. The guard $M$ reflects comparisons as above. No $V_i$ enters the packet. Its root must dive, but $M$ is too small and the variables miss $M$. The surcharge $2b+9$ is covered by the supply. This proves [the strict win for $(A,A)$](TreeThree/SectorSeventh.lean).

Using $U(M)$ in place of $D(U(S_4))$ would fail. Although it has the right size, it enters $[M,A,A]$. The rival play can use $(A,A)$ after $(M,T)$. The unary parent must be below the large root for this construction.

## Forcing the fifth and sixth pairs

After the fourth pair, use the smaller class $S'=\uparrow\{B,M,A\}$. A mixed pair with one component above $B$ must have its partner outside $S'$. The same holds after $(M,A)$. To prevent early choices of an outside component $C$ with size at most $b+5$, take as high those permitted pairs in which both components belong to $S'$ or strictly extend $C$. The strict extension alternative is tested separately in each slot. The exception to translation still cannot be high. It has an outside partner missing $C$.

[SectorExtend](TreeThree/SectorExtend.lean) gives a one-vertex extension $C^+$ still outside $S'$. Use

$$
 (M,A),\quad (B,C^+),\quad (A,A),\quad (C^+,V_i)
$$

starting at $2b+6$. Drop the first pair when starting at $2b+7$ after $(M,A)$. These are [legal high supplies](TreeThree/SectorSupply.lean) even if $C^+$ costs less than $b+6$. All the necessary trimming witnesses still have size at most $b+6$. For a proper predecessor the high class only grows, so the induction applies here too. [The resulting delay](TreeThree/SectorPhase.lean) concerns any occurrence and requires no assumption that every outside component occurs.

All initially affordable outside components at $2b+6$ have been excluded. The only pair left that fits is $(M,A)$. At $2b+7$ no pair using two components in $S'$ fits the new residual. An outside component must have size at least $b+6$, leaving exactly $b+1$ for its partner. This forces $B$ opposite $T$ with the stated exclusions. See [the two choices](TreeThree/SectorChoices.lean) and [the uncapped conclusion](TreeThree/SectorOpen.lean).

## Finite checks and limits

[The finite checker](tools/sector.py) grows all free shapes at the actual $b$ through excess six using compressed tip counts. It finds 46 choices at excess four and 325 at excess six, giving **13,474 compatible ordered choices** after the embedding exclusion. For each it checks the first six pairs, the four surviving generator pairs, the two initially affordable ones, the six fixed supply terms and the failed unary-parent shortcut. The count is computational. It gives the domain of the comparison and does not determine whether a given compatible choice is optimal.

[The prior-work review](PRIOR_ART.md#the-full-cut-after-six-pairs) records related exchanges and residual estimates. The next question is how to evaluate the two lengths while keeping track of their dependence on $A,T$.
