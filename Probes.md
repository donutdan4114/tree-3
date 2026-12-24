# Ten tests two costs above the opening

**Verified in Lean, 24 December 2026 UTC.** See [SecondProbe.ten, three and actual](TreeThree/SecondTen.lean) and [the menu construction](TreeThree/SecondMenu.lean). In the first unresolved Three block, the starting allowance is $t=844424930131967$. Given a proposed first shape $Z$ of cost $t$, construct at most **ten** shapes of cost $t+2=844424930131969$. In any longest play, $Z$ is the first move exactly when **none** of those test shapes occurs anywhere in the play. The tests depend only on $Z$. They do not require knowing the second move or enumerating the rest of the selected layer.

This is a different test from the two one-vertex extensions at cost $t+1$ in [Counting.md](Counting.md). It uses a layer one cost farther away. A membership test still requires information about the longest play. The result by itself does not decide which opening is best.

## Assumptions

A Three shape is an unordered multiset of three unlabelled rooted trees, each of size at least three. Pair instead has one singleton and two trees of size at least three. A shape fits another if its arms can be bijectively paired so that each embeds into its partner. Tree embeddings are injective, preserve pairwise lowest common ancestors, and allow the root to move. Write $A\le B$ for either kind of embedding. An embedding between equal-size trees is an isomorphism, so comparable shapes of equal total cost are identical up to the allowed permutations. A legal play starts with allowance $t$, gains one unit per turn, and forbids every earlier shape from fitting in any later one.

The argument works in either game whenever $Z$ has a largest arm $T$ of size $n\ge4$ and a strictly smaller arm $W$ of size at least three. At the actual starting allowance every Three candidate satisfies both requirements because $t>9$ and $t\equiv2\pmod 3$. Choose any such occurrences of $T,W$, once and for all. The third arm stays unchanged throughout the construction.

Let $X,Y$ be the actual first two moves. They have costs $t,t+1$. For completeness, a shorter first move has an affordable strict extension that could be inserted immediately before it. After $X$, any survivor costing below $t-1$ still has an affordable one-step extension avoiding $X$ by size. At cost $t-1$ there are two distinct extensions, at most one equal to $X$. At cost $t$, the two largest-arm extensions from [TagPeak.witnesses](TreeThree/TagPeakMeet.lean) cannot both contain $X$ unless the survivor equals $X$. Thus a second move below cost $t+1$ would again permit insertion. The second move exists because there are distinct shapes of cost $t$. Finally every shape of cost $t+2$ avoiding $X,Y$ must be selected. It is live and immediately affordable after those moves, so [Maxed.initial](TreeThree/Insertion.lean) applies to the optimal continuation. Conversely every shape of that cost containing either $X$ or $Y$ is absent.

## Constructing the tests

For a tree $B$, write $U(B)$ for a new unary root above it and $L(B)$ for one new leaf attached directly to its root. Write $U^2,L^2$ for performing the same operation twice. An *elongation* adds a child to a leaf. When instructed to elongate inside a smallest child subtree, choose any child of minimum subtree size and any leaf in it.

Construct a fixed menu $\mathcal A(T)$ of one-vertex extensions of $T$ as follows.

* If $T$ branches at the root, use $U(T),L(T)$ and an elongation inside a smallest child subtree.
* If $T=U(B)$, use $L(T)$ and three trees $U(B')$. For $B'$ choose $U(B)$, $L(B)$, and a third extension. If $B$ branches, the third is an elongation inside a smallest child subtree. If $B=U(C)$, the third is $U(L(C))$.

The three choices for $B'$ are distinct. In the branching case they have different root degrees. In the unary case $|B|\ge3$ and $|C|\ge2$, so $U(C)$ and $L(C)$ differ in root degree. Also $L(B)$ branches while the other two extensions are unary.

Use these probes, restoring the original $Z$ before constructing each one.

1. Replace $T$ by $U^2(T)$ or $L^2(T)$, leaving the other arms unchanged.
2. Replace $T$ by any member of $\mathcal A(T)$ and simultaneously replace $W$ by $U(W)$ or $L(W)$.

Every probe contains $Z$ and costs $t+2$. There are at most $2+2\cdot4=10$ probes, or at most eight for a branching $T$. Equivalent copies need only be tested once.

## Two properties of the menu

First, if a tree $a$ of size at least three fails to enter $T$, it also fails to enter at least one of $U^2(T)$ and $L^2(T)$. A branching root cannot map to either of the two extra unary vertices. A unary root mapping to the root of $L^2(T)$ has a child subtree too large to fit into either new leaf. All images below the root must therefore lie in the original tree. The same argument works with one application of $U,L$.

Second, the menu has at least three distinct members, and for **each** size-$n$ tree $a\ne T$ at least two members avoid $a$. This uses the one-tree extension argument in [ProfileResearch §3](ProfileResearch.md). Here are the details for the fixed menu.

* Suppose $T$ branches, with root degree $r\ge2$. The elongation keeps degree $r$ and has every child subtree of size at most $n-2$. Indeed a smallest child originally has size at most $\lfloor(n-1)/2\rfloor$, and the other children already have size at most $n-2$. Thus a unary $a$ fails to enter the elongation, since its child has size $n-1$. It also fails to enter $L(T)$ by the first property. A branching $a$ fails to enter $U(T)$. If it does enter $L(T)$, its degree must be $r+1$. To see this, the image omits exactly one vertex, which cannot be branching because it would be the meet of retained children. Omitting an immediate root leaf restores $T$, while every other legal deletion keeps the enlarged root degree. Therefore $a$ cannot enter the elongation, either at the root by degree or below it by size.
* Suppose $T=U(B)$. A branching $a$ can fit $U(B')$ only if it equals $B'$ by size, leaving at least two of the three choices. A unary $a=U(C)$ fails to enter $L(T)$. Since $C$ and $B$ are distinct trees of the same size at least three, either $U(B)$ or $L(B)$ avoids $C$. For that choice of $B'$, the tree $a$ fails to enter $U(B')$, since any embedding would put $C$ inside $B'$.

## Why absence recognizes the first move

If $X=Z$, every probe is absent. Now suppose $X\ne Z$. If either probe in step 1 occurs there is nothing left to prove. Assume both are absent. Say a move blocks a probe if it fits into it.

**Neither $X$ nor $Y$ can block both step 1 probes.** Any arm larger than $n$ would have to fit into both enlarged arms, since all unchanged arms have at most $n$ vertices. That is impossible by the first property above. Moreover $Y$ needs an arm larger than $n$ to block even one step 1 probe. Its total size deficit is just one, and the enlarged target arm has size $n+2$.

It remains to consider $X$ when all its arms have size at most $n$. Write $Z=Q\cup\{T\}$, with $Q$ the multiset of unchanged arms. If $X$ blocks a step 1 probe, the entire two-vertex deficit must occur at the enlarged arm. Hence $X=Q\cup\{a\}$ for some size-$n$ arm $a\ne T$. In a match into $Q\cup\{R\}$, the tree $a$ must fit $R$. Indeed the number of arms containing $a$ is one larger in $X$ than in $Q$, and any matching preserves or increases that number. This also handles repeated arms. By the first property, $a$ cannot fit both doubled extensions.

Both step 1 probes are absent, and each must be blocked by $X$ or $Y$. Thus each of $X,Y$ blocks one, and $Y$ has an arm larger than $n$. In a step 2 probe only the enlarged $T$ has size above $n$, and its size is exactly $n+1$. For each move with an arm larger than $n$, avoiding that one arm therefore excludes **at most one** choice from $\mathcal A(T)$, by equality at size $n+1$.

* If $X$ also has an arm larger than $n$, choose a menu member avoiding a large arm of each move. At least one of the three or more choices remains. Either extension of $W$ now works.
* Otherwise $X=Q\cup\{a\}$ as above. Choose an extension of $W$ avoiding $a$. This is possible since $|W|+1\le n$ and its two extensions differ. At least two menu members avoid $a$ by the second property. Choose one of them also avoiding the large arm of $Y$. The resulting probe avoids $Y$, and the multiplicity of arms containing $a$ is still one below that of $X$. Hence it avoids $X$ as well.

In either case a step 2 probe avoids both opening moves, so it occurs in the longest play. This proves the test.

## Finite check

[The test program](tools/opening_probes.py) fixes one choice of arms and leaves per candidate. It checks both required properties for unequal active sizes. Every probe contains the candidate. For every different first move, no legal second move covers all remaining probes. The table includes 2,819,254 ordered candidate and rival pairs. This is a local test of the argument, with no search for an optimal play. Here “extra” counts units above the minimum starting allowance, 7 in Pair and 9 in Three.

```text
arms=2 extra=1 candidates=8 distinct rivals checked=56
arms=2 extra=2 candidates=18 distinct rivals checked=486
arms=2 extra=3 candidates=76 distinct rivals checked=5700
arms=2 extra=4 candidates=176 distinct rivals checked=38720
arms=2 extra=5 candidates=602 distinct rivals checked=361802
arms=3 extra=1 candidates=12 distinct rivals checked=132
arms=3 extra=2 candidates=47 distinct rivals checked=2162
arms=3 extra=3 candidates=132 distinct rivals checked=19932
arms=3 extra=4 candidates=484 distinct rivals checked=233772
arms=3 extra=5 candidates=1469 distinct rivals checked=2156492
```

[Review and possible contacts](PRIOR_ART.md#review-of-the-ten-tests) · [Reconstructing both moves](Second.md)
