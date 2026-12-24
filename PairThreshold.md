# Exactly two spare vertices suffice for the pair division

**24 December 2026 UTC.** At the first input of the [five-row formula](FivePair.md), both trees can change. The earlier division needed a large starting budget. [Lean now gives the exact threshold](TreeThree/PairStartSplit.lean) for this pair class, and verifies that the division [fails one vertex below it](TreeThree/PairStartSharp.lean).

## The rule

Put $b=2^{48}$. The plain star $E$ has $b$ vertices. Extend one leaf of the star on $b-1$ vertices to get $Y$, also on $b$ vertices. A middle tree receives $Y$ and misses $E$. Play unordered pairs of middle trees from total budget $v$, increasing by one each turn. Forbid an earlier pair embedding into a later pair by either matching. Embeddings preserve meets, are injective and may move the root. Siblings are unordered.

Call a pair **strict** if both trees have more than $b$ vertices. Otherwise at least one is a copy of $Y$. In Lean the additional fixed arm $E$ costs $b$ throughout. A middle tree cannot receive it, so the full triple game has exactly the pair comparisons at allowance $s=v+b$.

| Initial pair allowance | What happens in every longest play |
| --- | --- |
| Less than $2b$ | No move fits. |
| $2b$ | Play $(Y,Y)$ and stop. |
| $2b+1$ | The first pair contains $Y$ and some later pair is strict. |
| At least $2b+2=562949953421314$ | Finish all the strict pairs first. Then keep one copy of $Y$ fixed. |

Write $a(r)$ for the longest pair play at $2b+r$, $p(r)$ for the maximum restricted to strict pairs at the same budget, and $u(r)$ for the longest single middle-tree play at $b+r$. For $r\ge2$ the exact equation is

$$
a(r)=p(r)+u(r+p(r)).
$$

[PairStart.split and factor](TreeThree/PairStartSplit.lean) prove the division and the length formula for an optimal history using the [single-arm translation](TreeThree/MiddleSingle.lean). The two functions on the right still need evaluation. In particular $r=2$ is now covered. [Ten pairs](StrictSeeds.md) can fit the strict first move at that input. All occur somewhere in every optimum. [Only the pair of double elongations can come first](InsideOpening.md). At $r=1$, [PairStart.sharp](TreeThree/PairStartSharp.lean) proves the reversed order above. The first two cases follow immediately from the least element.

## Why two suffice

The [earlier proof](MiddlePairs.md#further-cut-of-the-resulting-pair-game) works whenever the **current** pair allowance at the first literal $Y$ is at least $4b+5$. It remains to show the first such pair cannot come sooner, even if the starting allowance is only $2b+2$.

Put $k=b-3$. Write $G(V)$ for a new root with $k$ leaf children and one child $V$. Then $G(P_2)=Y$ and $|G(V)|=b-2+|V|$. Here $P_i$ is a path on $i$ vertices rooted at an end, $S_3$ a centred star on three vertices and $U$ a unary parent. Put

$$
A'=G(P_3),\qquad F'=G(S_3),\qquad D'=U(Y).
$$

These are three different one-vertex extensions inside the middle class. [Begin with four pairs](TreeThree/PairStartRows.lean)

$$
(A',A'),\quad(U(A'),F'),\quad(A',F'),\quad(F',F').
$$

The costs are $2b+2,2b+3,2b+2,2b+2$. The first pair needs two slots receiving $A'$. Each later pair has an $F'$ that cannot receive it. The second pair is larger than either subsequent pair. The third cannot enter the fourth. None can enter a pair with $D'$ because no arm used so far enters $D'$.

Next use $(D',G(V))$. At allowance $2b+6$ the variable $V$ has room for seven vertices. [StarWarm.payload](TreeThree/StarWarmPayload.lean) supplies at least $2^{1000t}$ terms from seven, where $t=844424930131967$. Keep just the first $20b$. All avoid a star with seven children, and all have at least three vertices. Indeed any two-vertex tree in that play would embed into every subsequent term. There is at least one term beyond the retained prefix. A comparison cancels the common $D'$, then recovers a comparison of the variables in the grafts. [PairStart.run](TreeThree/PairStartSupply.lean) verifies this strict play.

If the first pair containing $Y$ arrives at budget $w<4b+5$, discard through that pair and use this opening instead. The [packet replay](TreeThree/MiddleSingleReplay.lean) requires only $2w+2$ pair allowance and produces a pair containing $Y$ for each old subsequent term. None can receive a strict pair. We have gained more turns than were discarded and have more than enough allowance for the replay. This contradiction proves the required delay. Now [the earlier affordability argument](TreeThree/MiddleSingleSplit.lean) applies at the actual first literal pair.

## Why one fails

The only possible opening without a larger tree is $(Y,Y)$, which ends the game immediately. A two-term play exists. Thus any optimal opening at $2b+1$ has the form $(Y,D)$ for a middle tree $D$ of size $b+1$. Choose $C$ among $A',F'$ so $D$ does not enter $C$. At least one works by equal-size reversibility. The strict pair $(C,C)$ is live and affordable at the second allowance. [Insertion](TreeThree/Insertion.lean) makes it compulsory in an optimal suffix. This does not say it is the second move.

## A related one-tree construction

For every $k\ge6$ put $b=k+3$ in this paragraph, keeping $t$ fixed. With just one middle tree at $b+1$, [OneSpare.supply](TreeThree/OneSpare.lean) gives a play of at least $2^{1000t}$ moves. Start at $U(Y)$. For the next four trees give the root $k-1$ leaf children, a fixed $P_2$ and a second nonleaf child running through $S_3,P_4,P_3,P_2$. End with the grafts $G(V)$ using the whole payload. The two nonleaf children prevent a comparison into any graft. The initial unary extension needs a proper copy of $Y$, absent in both later families. This variant of [the proposed early construction](FiveUpper.md#ib-small-s) gives a lower witness. It does not establish that $U(Y)$ is an optimal first move.

[Independent review of the threshold](PRIOR_ART.md#the-sharp-pair-threshold) · [One-tree review](PRIOR_ART.md#one-spare-vertex-in-the-middle-class) · [Finite comparisons](tools/pair_threshold.py)
