# A compulsory extension and a final row with one variable tree

**25 December 2026 UTC.** Use the [strict pair game](Sector.md) with $b=2^{48}$, $d=b-2$ and $t=3b-1$. Each arm has more than $b$ vertices and maximum outdegree at most $d$, and receives $D(P_2)$. Here $D$ pads a root with tips to degree $d$. Write $X\le V$ for moving-root, injective meet-preserving embedding. Identify arms up to mutual entry. Each pair is unordered. The sum of its sizes has an inclusive allowance starting at $2b+2$ and increasing by one per turn. No pair can enter a later pair by either matching.

The first eight pairs in every optimum now have the form

$$
(B,B),\ (B,M),\ (M,M),\ (B,A),\ (M,A),\ (B,T),\ (A,A),\ (M,W).
$$

Here $B=D(P_2,P_2)$ and $M=D(S_4)$, where $P_i$ and $S_i$ are the path and root-centred star on $i$ vertices. The three variable arms $A,T,W$ all miss $B,M$, and

$$
 |A|=b+4,\quad |T|=b+6,\quad |W|=b+7,\qquad A\nleq T,\quad T\le W,\quad A\nleq W.
$$

In particular, $W$ extends $T$ by one vertex. The [first eight pairs](TreeThree/TerminalBridgeMain.lean) give a [common opening in the original game](TreeThree/TerminalBridge.lean) through the fifteenth move of this block. It uses all 844,424,930,131,986 vertices allowed. The fixed third arm adds $b+4$ and the coloured context adds five to the pair cost $2b+9$. This statement holds for either earlier side.

## Length identity

Fix any compatible $A,T$ as in [the previous split](Sector.md#the-length-reduction). Let $H$ be its upper game, of length $h$ when played optimally. Work inside the strict arms and set

$$
 F=\uparrow\{M,A,T\}\setminus\uparrow B,\qquad
 E=F\setminus\uparrow\{M,A\}.
$$

After $(A,A)$, the permitted pairs in $H$ have both arms in $F$ and at least one in $E$. The bans on $(M,M),(M,A),(A,A)$ exclude all other pairs within $F$. Each arm in $E$ receives $T$. The only arm in $F$ entering $T$ is $T$ itself.

Start at $2b+9$. Write $p$ for the longest play in this restricted game with neither arm equal to $T$. Larger arms receiving $T$ remain available. Write $L(F,s)$ for the maximum on single arms in $F$ starting at size allowance $s$, increasing by one each turn. Then

$$
\boxed{ h=1+p+L(F,b+3+p). }
$$

[The Lean proof](TreeThree/TerminalLength.lean) uses $n=b-4$ and counts an extra fixed star of size $b$ in its pair costs. It charges one move for $(A,A)$. [The split](TreeThree/TerminalSplit.lean) forces every optimum to play all $p$ terms before the first occurrence of $T$ itself as an arm. All remaining pairs in $H$ have the form $(T,V)$ and at least one such pair occurs. A crossed comparison could send $V$ to $T$ and $T$ to the other variable arm. Transitivity still gives the variable-arm comparison. Thus [dropping the common arm](TreeThree/TerminalCount.lean) gives exactly the one-tree game at allowance $2b+9+p-(b+6)$.

The two quantities on the right remain unevaluated. This reduces one of the regional length problems in [the linked maximum](TreeThree/SectorLength.lean). Both global bounds on TREE(3) are unchanged.

## Why the eighth pair extends T

At $2b+9$, the arm in $E$ costs at least $b+6$. If larger it has size $b+7$, and its partner must be $M$. Otherwise the pair is $(P,T)$, with $M\le P$ and $|P|\le b+3$.

[Two distinct one-vertex extensions](TreeThree/TerminalCovers.lean) $X,Y$ of $T$ are available in $E$. The proof includes [low-degree changes](TreeThree/TerminalCoversBase.lean) and [changes at full degree](TreeThree/TerminalCoversFull.lean). For branching $A$, one can use a unary parent above $T$ and a separate change at its first branching root. For unary $A$, one must keep its child out of the proper branches. At degree $d$ the unique nonleaf child is binary throughout, by the exclusions of $B,M$. Only this small child needs to be changed there.

Use $(M,X)$ followed by $(V_i,Y)$, with the [earlier supply](Sector.md#the-shared-supply-and-the-seventh-pair) of $V_i$ receiving $M$ and missing $B$. Distinct equal-size extensions cannot enter one another. None of these pairs can enter any row $(T,V)$ with a strict partner, since neither arm can enter $T$. In particular this gives the direct corollary

$$
p\ \ge\ Z=2^{1000t}=2^{844424930131967000}
$$

from [eighthSupply](TreeThree/TerminalEighthRows.lean) and optimality of the prefix. This is a local length estimate.

After the rival $(P,T)$, no later arm receives $P$. An arm receiving it would receive $M$, and its partner would then have to take $T$. Map each later pair $(U,V)$ to $(T,[P,U,V])$, where brackets add one root. Comparison of packets cannot dive into a variable missing $P$ or into the smaller marker. Alignment forces the markers together and recovers the original comparison. The supply pays for this extra size, cannot enter any translated pair and yields a strictly longer play. This proves [the eighth pair](TreeThree/TerminalEighth.lean). The winning $W$ need not be one of the two extensions used to refute the rival.

## Why the fixed row comes last

In this paragraph $s$ includes the fixed star of size $b$. Consider the first pair $(T,C)$ with an exact copy of $T$, at allowance $s$. Put $G=[M,C]$. No later arm can receive $G$, since its partner would then have to take $T$, violating the earlier pair. The [guarded replay](TreeThree/TerminalGuard.lean) maps every later pair $(U,V)$ to $(T,[G,U,V])$ starting at $2s+5$. Its length is unchanged. If $s<20(b+4)$, discarding everything up to and including $(T,C)$ in this game and using the supply before the replay would strictly increase the length.

Suppose a later pair without $T$ itself costs more than $s$. [Prune it](TreeThree/TerminalTrim.lean) while keeping small witnesses which fail to enter $T$. Keep $M$ or $A$ where possible, and otherwise a one-vertex extension of $T$ inside the arm. Descending from cost $s$ gives at least $s-4(b+4)$ terms. After them [insert](TreeThree/TerminalFill.lean) $4(b+4)+6$ terms pairing $T$ with a tree having a decreasing unary stem over a degree-four root with $G$ and three tips. The branching root cannot align at the ternary packet or enter a variable missing $G$ or the smaller guard. [Joining these plays](TreeThree/TerminalPay.lean) pays for the replay and gains length. The earlier prefix misses the prunings by transitivity and cannot fill the $T$ slot of any added pair.

All later pairs without $T$ must therefore cost at most $s$. Now propose $(T,UC)$, where $U$ adds a unary parent. It cannot already occur in the remaining play since it receives $(T,C)$. If $(T,C)$ has slack, the extension can be inserted. With no slack, even one later pair without $T$ gives room for the extension through the [insertion criterion](TreeThree/TerminalMove.lean). Every predecessor of that later pair in the remaining play is affordable at $s$, and the later pair cannot enter the proposed extension. This proves [full cost and the uninterrupted final row](TreeThree/TerminalCut.lean).

## Finite checks and limits

[The enumeration](tools/terminal.py) uses integer tip counts at the actual degree. It visits the 13,474 compatible ordered choices of $A,T$ and counts 116,361 triples $A,T,W$ satisfying the local tests. It adds a tip or inserts a unary parent in every position, including over the root. These exhaust one-vertex extensions since a new branching vertex separating two old images would be their meet and would already have to be an image.

| Extensions per choice | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of choices | 10 | 77 | 300 | 650 | 1,531 | 3,022 | 4,117 | 2,791 | 945 | 31 |

For example, $A=D([P_2,S_3])$ and $T=D([P_3,P_4])$ give the four extensions $UT$, $D(U[P_3,P_4])$, $D([P_4,P_4])$ and $D([P_3,P_5])$. A unary parent is unsafe in general. With $A=UD(P_5)$ and $T=D(P_8)$, one has $A\nleq T$ but $A\le UT$.

The Lean argument uses only the two extensions it constructs. The histogram and the example are finite computations. Local permission does not decide whether a choice occurs in any optimum. See the [review and precedents](PRIOR_ART.md#the-eighth-pair-and-the-final-row).
