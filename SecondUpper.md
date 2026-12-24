# Nonstar upper arms on the second move

**Lean result, 24 December 2026 UTC.** Starting from [eleven candidates](SecondStar.md), [SevenList.uppercase](TreeThree/SevenList.lean) excludes the four $ACF$ with $C\in\{X,Y\}$ and $F\in\{UE,G(P_2)\}$. The argument below records the original approach followed by [the version checked in Lean](#a-longer-delay-and-one-common-code). See [the earlier review](PRIOR_ART.md#eleven-and-seven). This step leaves **seven candidates**

$$X^3,\ Y^3,\ EX^2,\ EXY,\ EY^2,\ AZX,\ AZY.$$

We use only the first move $AE^2$, the proposed second move $ACF$, and the unchanged allowance $t+i$. Here $m=281474976710655$, $t=3m+2$, $d=m-1$, $A=S_m$, $E=S_{m+1}$, $Z=S_{m+2}$, $X=UA$, $Y=H(P_2)$, $U$ adds a unary parent, $H$ a root with $m-2$ additional leaves, and $G$ a root with $m-1$ additional leaves. Recall $D_3$ is the complete $d$-ary tree of height three in vertices.

## Two related codes

We need a code $J(T)$ for middle arms and a code $K(W)$ for upper arms avoiding $F$. They will have these properties.

* Each code reflects comparisons among its own inputs. $J(T)$ is middle, $K(W)$ upper.
* The wrapped arm $B(T)=\operatorname{node}[D_3,D_3,J(T)]$ remains middle, contains $X,Y$, and reflects comparisons of middle inputs. This is by common-child cancellation at aligned roots. On a dive the target marker is too small and entry into $J(T')$ suffices. In addition, $B(T)\le K(W)$ implies $T\le W$.
* All $K$ outputs avoid the star $Z$ and certain other upper markers specified below.

For $F=UE$ use $J(T)=T$. An upper arm $W$ avoiding $UE$ has its only vertex with at least $m$ children at its root. List its children in any order as side subtrees of a binary right spine terminating at $E$. Use this spine for $K(W)$. Since side subtrees avoid $E$, comparisons of two such codes assign different source side subtrees to different target sides. Every continuation contains $E$, including the terminal itself, so none enters a side. A nonempty spine also strictly exceeds the terminal in size. At every aligned spine node the continuation must take the continuation. Thus matching reflects. The only vertex of degree at least $m$ is in the terminal $E$, so $K$ avoids both $Z$ and $G(P_2)$. The root of $B(T)$ has arity three, so it cannot match any spine node. It cannot enter the terminal star either, by size. It must enter a side subtree of $W$, which suffices for $T\le W$.

For $F=G(P_2)$, every vertex of $W$ with at least $m$ children has only leaf children. Encode $W$ recursively as follows.

1. Encode a singleton by $E$.
2. Encode a pure star with $r\ge m$ leaves by $G(P_{r-m+2})$.
3. At any other root keep the root and encode every child subtree.

The first two cases are terminals of the coding. Their roots have $m$ children, while every other coded root has fewer. Every code contains $E$, and no terminal has a proper subtree containing $A$. Terminal comparisons reflect by degree and path length. A terminal entering a nonterminal must dive, and a nonterminal cannot enter a terminal since it contains $UE$. Thus comparisons reflect by induction on the target, including arbitrary child permutations at aligned roots. The only degree-$m$ vertices are terminal roots, with at most one nonleaf branch and that branch a path. This excludes $Z$ and also two markers of size $m+3$, namely $Q'$ with $m-2$ leaves and two $P_2$ children, and $Q''=G(S_3)$.

Here $J$ replaces each leaf of a middle input with $A$, keeping the rest of the tree unchanged. All outputs remain middle. It reflects comparisons since a nontrivial input has output containing $UA$, which cannot enter the leaf code $A$. The same induction gives $J(T)\le K(W)\Rightarrow T\le W$. A leaf input needs no check. For a nontrivial input the occurrence of $UA$ excludes all terminal targets, and at every other target the original root and its children were retained. This proves the required implication for $B$ as well.

## A replay with a permitted cross comparison

Write $F_R(V)$ for the fork on $R,V$. Every suffix move belongs to one of four types.

1. With an arm missing $A$, retain that arm and guard both others by $F_E$.
2. With three middle arms, apply $B$ to each.
3. With one upper arm $W$ avoiding $F$ and two middle arms $T,V$, use $(K(W),B(T),B(V))$.
4. With one upper arm $W$ containing $F$ and two middle arms $T,V$, both middle arms must avoid $C$. Otherwise $ACF$ would enter. Use $(F_Z(W),T,V)$.

The first move $AE^2$ excludes two upper arms whenever every arm is high, making the list exhaustive. Upper counts in the four images are respectively two, zero, one and one. The first image also lacks a high arm. A type 4 image cannot enter type 3 because $Z$ misses $K(W)$. Neither type 2 nor type 3 can enter type 4 because both middle slots there miss $C$ while every $B$ contains $C$.

This leaves only comparisons within the same type and from type 2 to type 3. Within each type the original arms compare by the code properties and fork cancellation. In the remaining direction one of the three $B$ arms enters $K(W)$, so again the corresponding original arm enters $W$ by the cross implication. Thus no forbidden comparison is introduced even in this direction.

Use $2^{600}$ copies of each move, with $j=2^{600}-1,\ldots,0$ unary parents added to one guarded fork in types 1 and 4, or one $B$ in types 2 and 3. The upper counts and exclusions persist. For the comparisons above, the source padding can be discarded and any target padding on a guarded arm must be traversed by the branching source root. The costs within a group strictly decrease. The binary spine uses $|W|-1$ vertices in the sides, one fork per child and $m+1$ terminal vertices. A star with $r$ leaves in the second code becomes a tree on $r+2$ vertices. Each of $J,K$ has size at most $(m+2)$ times its input size, and the additional fixed overhead per triple is at most $6|D_3|+3m+9$. Since $|D_3|<m^2$, every copy has size at most $2^{600}(r+2)$ at old allowance $r$.

## A preliminary play paid for by the extra upper markers

Begin with $(A,E,E)$ and $(Z,C,A)$. Choose the rest according to $F$.

* If $F=UE$, put $Q=G(P_2)$, of size $m+2$, and continue immediately.
* If $F=G(P_2)$, play $(Q',C,A)$ at index two. Put $Q=Q''$ of size $m+3$.

The different upper markers in each case are incomparable. The only upper slot must receive the only upper arm of an earlier triple after the initial move. Now play these rows.

1. $(Q,C,X)$.
2. $(Q,C,H(W))$ for $W=S_3,P_4,P_3,P_2$ in order.
3. $(Q,L(V),A)$ for the binary comb play [Layers.blocks](TreeThree/Layers.lean) with parameters $1,2,7$. Take $L(V)=UH(V)$ for $C=X$, and $L(V)=H(V)$ for $C=Y$.

Put $a=|Q|-m$ (two or three). Row 1 costs $t+a$ at index $a$. Row 2 costs $t+a-2+|W|$ so $W$ starts at allowance three. Row 3 starts at index $a+5$ and costs at most $t+a-2+|V|$, allowing the stated seven. Every $V$ has at least one fork, so $H(V)$ contains $Y$. Since the inputs are binary, $H(V)$ misses $X$ and $E$ and reflects comparisons. So does the extra unary operation as regards reflection. Row 1 misses row 2 by cancellation of $Q,C$ and the absence of $X$ in $H(W)$. Both miss row 3 since both earlier middle arms strictly exceed $A$. Within each row the common arms cancel. The two-fork comb stage reaches allowance $\mathrm{ack}(4,1)+5=65538$ and the one-fork stage raises it to $2^{65537}$. This gives more than $2^{1000}$ moves.

Every preliminary triple is all-high. The initial triple has two upper arms. Each subsequent triple has a unique upper arm missing from every $K$ output and a middle arm containing $C$. This blocks entry into all four image classes. The initial copied suffix requires at most $2^{600}(t+4)<2^{1000}$ and each group buys the next $2^{600}$ increase. Replacing two moves by this beginning and replaying the rest gives a strictly longer play, a contradiction.

The proof does not cover $F=Z$. There the upper avoiders can have arbitrary structure with degree at most $m$. The current construction does not give an upper code missing the extra markers needed for the preliminary play.

## A longer delay and one common code

**Verified extension, 24 December 2026 UTC.** A blocker is any move matching a proposed target. With $k=2^{999t}$, the same proof applies to a blocker of $ACF$ at any index $p<k$. Every suffix move then avoids both $AE^2$ and $ACF$ by transitivity, even when the supposed blocker is smaller. The preliminary play above changes only in its last row. Substitute [StarWarm.payload](TreeThree/StarWarmPayload.lean) at allowance seven. Each $V$ has at least two vertices and degree at most six. Thus $H(V)$ contains $Y$ and misses $X$ and $E$. No fork in $V$ is needed. At $a+5+i$ the required cost is $t+a-2+|V_i|$ for $C=X$ and one less for $C=Y$. With $b=2^{600}$ descending copies, $b(t+p+3)\le2^{601+999t}\le2^{1000t}$ as in [the mixed delay](SecondStar.md#the-delay-checked-in-lean). The preliminary play exceeds the discarded length, so the same contradiction follows. Insertion at $k$ then forces every eligible predecessor of $ACF$ in the suffix.

One can combine the two cases in which all arms miss $F$. In the $G(P_2)$ case use one map $f$ on all $F$-avoiders. A leaf becomes $A$, a pure star with $r\ge m$ leaves becomes $G(P_{r-m+2})$, and all other roots are retained with children recoded. This preserves presence or absence of $E$. In the $UE$ case take the raw input on middle arms and the binary spine on upper arms.

Use these images unchanged for upper arms. For a middle input $T$, put the fork $[D_3,f(T)]$ under a root beside two new leaves. This wrapper of arity three still has to dive through any binary spine, and common-child cancellation applies twice. The shared code reflects comparisons including a wrapped middle source entering an upper target. The last two slots in a coded triple are both middle and contain $D_3$. The two other image classes are unchanged. These three classes suffice for the same exchange.

The [packing argument](TwoRows.md#packing-three-arms-or-two) now handles $F=Z$. [Review and search scope](PRIOR_ART.md#four-more-delayed-targets).

[SevenPath](TreeThree/SevenPath.lean) and [SevenSpine](TreeThree/SevenSpine.lean) check the maps and prices. [SevenKit.Kit.compare](TreeThree/SevenKit.lean) checks the padded comparison of coded triples when the third target arm is middle. The terminal code can send $E$ to $F$ itself. Preservation of the degree threshold suffices. The target padding must stay on a middle slot. In the last image class, both unguarded slots miss $C$ and $E$. Consequently no **distinct** pair of slots can receive $C$ and $E$ there. Checking only that two copies of $C$ cannot enter would leave a gap.

[SevenTarget.code](TreeThree/SevenTarget.lean) verifies all three image classes and the price. [SevenWarm.spine and path](TreeThree/SevenWarm.lean) check the long preliminary plays. [PrefixReplay](TreeThree/PrefixReplay.lean) combines these ingredients. [SevenList.delay and forced](TreeThree/SevenList.lean) give the delay and suffix membership of eligible predecessors. Taking the target itself is allowed since it costs $t+1$. The subsequent [proof for three unary extensions](CubeDelay.md) eliminates $X^3$.
