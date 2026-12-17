# Profiles of legal tree ideals

This paper argument gives an exact recurrence using one rank of trees and a nonnegative integer. It removes all choices during stretches with excess affordable moves. A small counterexample rules out one natural attempt to replace the rank by its cardinality alone.

The three classes considered are all one-colour trees, the [nonbinary class $A$](Noncomb.md), and [the two-colour class $D$](WCompare.md) in which at least one vertex is 0, the zeros form an antichain and each zero has at most one child. No assertion about the optimality of the opening in WCompare is used. Trees are nonempty, unordered and rooted, considered up to isomorphism. Embeddings preserve colours and binary meets and allow root movement. Rank means vertex count. The turn budget begins at $t$ and increases by one each move.

## 1. Passing from histories to ranks

A strict comparison increases rank. Indeed a bijection preserving meets also reflects them. A comparison with a rank gap factors through every intervening rank. To see this, retain the image in the larger tree. Any extra leaf or unary vertex can be deleted, splicing a unary edge or moving the root if necessary. If none exists, a deepest extra vertex has at least two children, each retained. Their meet would have to be retained, a contradiction. Repeat until only the image remains. All intermediate trees are eligible, by upward closure from the smaller tree in $A$, and by containing a zero while avoiding the two forbidden patterns in $D$.

Write $T_k$ for the whole eligible rank. For $F\subseteq T_k$ let $\Delta F$ be the eligible rank-$(k-1)$ predecessors, $\downarrow F$ the inclusive eligible down-set and $\rho(F)=|\downarrow F|$. Define

$$
N(F)=\{z\in T_{k+1}:\Delta\{z\}\subseteq F\}.
$$

Each class has a minimum rank $m$, respectively $1,4,1$. Every member of rank above $m$ has an eligible immediate predecessor, by interpolating from a singleton, a three-leaf star, or a zero singleton as appropriate. Each eligible member can also be extended by prepending a unary root, coloured 1 in $D$. Thus $N(\varnothing)=\varnothing$ for $k\ge m$ and $\downarrow T_k$ contains all earlier eligible ranks.

A longest history forms an ideal $S$. If $X\preceq Y$ with $Y$ played and $X$ missing, insert $X$ immediately before the first played $Z\preceq X$, or at the end if there is none. That location is after $Y$, so the size fits. The prefix cannot enter $X$ by the choice of location. No suffix term can contain $X$ because it would also contain $Z$. This contradicts optimality. Furthermore every tree of size at most $t$ is present. A missing one could be put first since it cannot enter a member of the ideal.

For a fixed finite ideal write $F_k=S\cap T_k$, $A_k=\sum_{i\le k}|F_i|$. Let $p(k)$ count its members whose supertrees in $S$ all have size at most $k$. The [scheduling criterion](TreeThree/Profile.lean) for a play of length $|S|$ is

$$
p(k)\ge\min(|S|,k-t+1)\qquad(k\ge t).
$$

Necessity follows by considering the moves through turn $k$. For sufficiency sort by increasing largest size of a selected supertree and break ties by decreasing size. Every comparison places the larger object earlier, and each move meets its budget by the count inequality. Interpolation now gives the local formula

$$
p(k)=A_k-\rho(\Delta F_{k+1}).
$$

Indeed a member of rank at most $k$ lies below a larger selected tree of rank above $k$ exactly when it lies below a selected tree of rank $k+1$.

## 2. A transition rule with at most one deletion

If $t<m$ the length is zero. Otherwise start at $(k,F,c)=(t,T_t,0)$. In a state let $F=F_k$ and

$$
c=A_k-\rho(F)-(k-t)=p(k-1)-(k-t).
$$

Thus $c$ counts the surplus of already affordable positions. While $F$ is nonempty, put $H=N(F)$. Choose the next rank $G$ by this rule.

* If $c>0$ or $\Delta H\ne F$, take $G=H$.
* Otherwise define $\Gamma_F(x)=\{z\in H:x\preceq z\}$ for $x\in F$. Choose an $x$ with inclusion-minimal $\Gamma_F(x)$ and take $G=H\setminus\Gamma_F(x)=N(F\setminus\{x\})$. Equal neighbourhoods give identical choices.

Move to

$$
\boxed{(k+1,\ G,\ c-1+\rho(F)-\rho(\Delta G)).}
$$

When $F=\varnothing$, return the **endpoint** $k+c$. Maximize over the possible choices. Subtract $t$ for the maximum length.

**Proof.** At a nonempty rank $A_k=c+\rho(F)+k-t\ge k-t+1$. For any candidate $G\subseteq H$, the requirement through turn $k$ is exactly that the displayed new surplus be nonnegative. In particular, when $c=0$ it suffices and is necessary that $\Delta G$ omit at least one member of $F$. This also proves the update using $\rho(G)=|G|+\rho(\Delta G)$.

In an optimum $G$ must be inclusion-maximal among the admissible candidates. Otherwise enlarge it, keeping all other ranks fixed. All new members have their lower sets in the old ideal. For budgets below $k$ the profile is unchanged, since every smaller predecessor was already below a selected rank-$k$ tree. At $k$ the replacement satisfies the test by assumption. At larger budgets every added rank-$(k+1)$ tree contributes one to the count, and no old ready tree becomes unready. Hence the enlargement gives a longer legal ideal.

If $H$ passes the test it is the unique maximal candidate. Otherwise every admissible candidate omits all of $\Gamma_F(x)$ for at least one $x\in F$, and these neighbourhoods are all nonempty. The maximal candidates are exactly the listed complements. In this second case $\Delta G$ loses precisely the members with the same neighbourhood as the chosen $x$. The terms released below them are counted by the difference in $\rho$, so the update also handles multiple releases.

Conversely every finite path gives a schedulable ideal on truncating at its last rank. The earlier tests were enforced by the updates, and after truncation all selected terms are ready by the last rank. No infinite path is possible, since it would give arbitrarily long legal plays, contrary to finite branching and Kruskal's theorem. At the first empty rank $A_k=k-t+c$, proving the endpoint formula. This includes the case $H=\varnothing$ at the preceding step.

### Skipping deterministic steps

When $c>0$ the next $c$ ranks are forced, with empty ranks interpreted as staying empty. Write $F_0=F$ and $F_i=N^i(F)$. Equivalently, $F_i$ consists of all rank-$(k+i)$ trees whose rank-$k$ predecessors lie in $F$. After $r\le c$ steps the surplus is

$$
c_r=c-r+\rho(F)+\sum_{i=1}^r|F_i|-\rho(F_r).
$$

This follows by telescoping. If the family becomes empty early, the empty steps preserve the returned endpoint. The formula skips choices, though computing the intermediate cardinalities can still be expensive.

## 3. Two initially tight turns

For all three classes, $t\ge4$, every optimum has $p(t)=1$ and $p(t+1)=2$ whenever the length is at least two. In $A$ at $t=4$ there is only the star and the length is one.

Here are the extension facts needed for this assertion. Let $UX$ prepend a unary root, coloured 1 in $D$. For a one-colour tree or a tree with root 1 let $LX$ add one leaf to the root, coloured 1 in $D$.

* Among rank-$n$ predecessors of $UX$ with $n=|X|$, every tree distinct from $X$ has a strictly longer initial unary run, counting only unary 1s in $D$. Indeed, deleting a vertex in the initial run simply restores $X$.
* Among rank-$n$ predecessors of $LX$, any distinct tree has larger root degree or, with the degree unchanged in $D$, more immediate 1-leaves. A deletion preserving the old degree has to remove an immediate leaf. Removing a 1-leaf restores $X$. In the one-colour case only the degree increase is possible.

These facts follow from the one-vertex deletion description above, for $n\ge2$. In the full rank the upper neighbourhoods are distinct, since equality for two different trees would force the unary-run statistic to increase in both directions. The same holds after excluding one rank-$t$ tree $Y$. If $Y$ lacks an initial unary root of the prepended colour, $U$ preserves avoidance. Otherwise $L$ preserves avoidance because the new leaf cannot accommodate the child subtree of $Y$, which has size at least three. In $D$, on a tree with root 0 use $L$ inside its sole child in this latter case. A 1 above a zero is impossible in that tree. Every same-rank eligible predecessor of this extension still has root 0, as the only zero must be retained. The degree statistic applies to the monochrome child. For trees with root 1, the predecessors of $LX$ at the old rank still have root 1. Thus in either case an available extension exists and distinct neighbourhoods follow from the strict increase argument.

We also need that every rank-$t$ tree $X\ne Y$ has **two** different one-vertex extensions avoiding $Y$.

For one colour put $n=t\ge4$. If $Y$ has unary root, $LX$ works. If $X$ branches at the root, elongate a leaf of a shortest child branch. Every resulting child has at most $n-2$ vertices. Indeed the other branches together have at least two vertices unless $n=3$ or one chose the longer branch of a fork with a leaf arm. Thus $Y$ cannot enter. If $X$ is unary, extend its child while avoiding the child of $Y$. Use $U$ if the latter branches and $L$ otherwise. A dive of $Y$ into the extended child would also embed its own child there. This gives a second extension with unary root.

If $Y$ branches, $UX$ works. For branching $X$, either $LX$ also works or $Y$ has larger root degree than $X$. In the latter case elongate any leaf. The root degree stays fixed and no child has size $n$, so $Y$ cannot enter. For unary $X=UZ$ choose a one-vertex extension of $Z$ different from both $X$ and $Y$ and prepend a unary root. Such a choice exists since every one-colour $Z$ of size at least three has at least three extensions. Besides $UZ$ and $LZ$, elongate a leaf if $Z$ branches, or use $U(LZ')$ if $Z=UZ'$. These constructions preserve membership in $A$ when $X$ belongs to $A$.

For $D$, if $X$ has root 0 and $Y$ has root 1, extend the sole monochrome child of $X$ in two different ways. If both have root 0, use $UX$ and extend the monochrome child avoiding the corresponding child of $Y$ by the $U$ or $L$ rule. If $X$ has root 1 and $Y$ has root 0, take $UX,LX$. If both have root 1 and $Y$ is unary, either colour for the added root leaf works. Finally suppose $X$ has root 1 and $Y$ branches at a 1-root. Use $UX$ and try adding either colour of leaf at the root. If both additions admit $Y$, its root degree must be larger than that of $X$, since an unchanged degree would require replacing a root leaf by the other colour in two opposite directions. If $X$ is unary this is impossible, as $Y$ would have two arms of sizes 1 and $n-2$, and its unique leaf arm would need both colours. Otherwise elongating a leaf with a 1-child preserves $D$ and avoids $Y$ by degree and size.

The first transition therefore removes a single rank-$t$ tree $Y$ from the supported rank. No lower member loses all support, since each eligible rank-$(t-1)$ tree has at least two extensions, using $U,L$ or extending inside a 0-root. This gives $p(t)=1$. The second transition in the family avoiding $Y$ again removes just one supported tree. The two-extension lemma keeps every other rank-$t$ tree supported, hence also their predecessors. The new release is one and $p(t+1)=2$.

## 4. A finite cutoff for trees without arbitrarily large extensions

Fix the avoidance constraints at a given rank. Suppose all forbidden patterns have size at most $k$, with $k\ge4$. For example, to describe the ranks generated by repeated $N$ above a family $F\subseteq T_k$, forbid all of $T_k\setminus F$.

Let $m_k$ count all rooted tree types of sizes 1 through $k$ over the palette, including types outside the eligible class. Put $d=k-2$ for one colour and $d=2k-4$ for $D$. Every surviving eligible tree without arbitrarily large surviving extensions has size at most

$$
\sum_{j=0}^{m_k-1}d^j .
$$

First, a vertex with $k-1$ same-coloured children permits adding another leaf of that colour. Any newly created embedding of size at most $k$ using this leaf would leave at least one of those $k-1$ old branches unused. Indeed a source using the new leaf and touching all those branches must also use their common parent as a meet. Relocate the image of the new leaf to the unused child. All meets are preserved. This works repeatedly, and in $D$ that parent is necessarily a 1. Hence a tree with only bounded extensions has degree at most $d$.

Second, at every vertex record the set of all patterns of size at most $k$ entering the subtree. These sets are nonempty and nested along a branch. If a parent and child have equal sets, insert a unary copy of the parent's colour immediately above the child. The resulting branch contains the old child subtree and enters the old parent subtree. Its set of patterns is therefore unchanged. In $D$ the parent cannot be 0, since its child would lack the zero singleton. The modified tree stays eligible.

Equality of these sets is preserved by any surrounding context. A small pattern entering a larger rooted tree either enters one child or matches the root using an injection of its children, each itself small. Thus substituting the modified subtree changes no comparison with the forbidden patterns. Iteration gives arbitrarily large extensions. In the bounded case the sets must strictly decrease on each edge, giving at most $m_k$ vertices per path. This proves the cutoff. It applies while the forbidden set is fixed, and does not cap the ranks reached after new prohibitions are imposed.

## 5. No nested shadow minimizers even in the nonbinary game

Consider rank 7 in $A$. For a family $J$ of this rank ask for the smallest possible $|\Delta J|$ at a fixed cardinality, or the smallest possible $\rho(\Delta J)$ counting its entire strict down-set. Neither objective admits a single ordering of the rank whose every initial segment minimizes it.

Write $e$ for a leaf, $U$ for a unary root and brackets for a branching root. The rank-5 trees are $a=[e,e,e,e]$, $b=[e,e,Ue]$, $c=U[e,e,e]$. All have the same unique rank-4 predecessor. The rank-6 table gives the nine types and their rank-5 shadows.

| Name | Shape | Shadow |
|---|---|---|
| A | $[e,e,e,e,e]$ | a |
| B | $[e,e,e,Ue]$ | ab |
| C | $[e,e,[e,e]]$ | b |
| D | $[e,e,U^2e]$ | b |
| E | $[e,Ue,Ue]$ | b |
| F | $[e,[e,e,e]]$ | c |
| G | $U[e,e,e,e]$ | ac |
| H | $U[e,e,Ue]$ | bc |
| I | $U^2[e,e,e]$ | c |

The following is the multiset of rank-6 shadows of the 25 rank-7 trees. Each string is one set. It can be checked by adding a leaf at a vertex or inserting a unary vertex, including above the root, in the nine trees above. Identify equal shapes and record all parents.

| Shadow size | Shadows, retaining multiplicities |
|---|---|
| 1 | A, D, E, F, I |
| 2 | AB, BC, BD, BE, CF, CD, CD, CE, DE, FG, FH, FI, FI, AG, CH, DH, EH, GI, HI |
| 3 | BGH |

A set of letters supports as many rank-7 trees as there are listed strings contained in it. Two letters support four trees only for FI, using two singletons and both copies of the pair. Thus a minimizing four-tree family has shadow FI and total strict down-set size $2+1+1=4$.

Five trees require three or more letters. CDE supports six, and its total strict down-set size is $3+1+1=5$, the minimum. Any five-tree family extending the minimizing four-tree one needs a third letter besides FI. This introduces another rank-5 predecessor since only F and I have shadow contained in c. Its total cost is at least six.

For the immediate-shadow objective take nine trees. Three letters support at most eight strings, counting three possible singletons, three pairs with at most one extra copy and one triple. BCDE supports nine, so the minimum is four. Four letters containing FI support at most eight. Indeed FI contributes four. Each extra letter contributes at most two from singletons and pairs with FI, with two only for G and H. GH contributes no pair. The only double pair left is CD, whose letters contribute just one each against FI. The triple BGH requires three extra letters. Thus no minimizing nine-tree family extends the minimizing four-tree one.

This obstruction concerns arbitrary families in one rank. It leaves open whether a compression tailored to the particular families reached by the transition rule exists.

