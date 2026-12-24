# Three tests for a proposed first move

**Paper argument, 24 December 2026 UTC.** The [ten-test theorem](Probes.md) has a Lean proof. The improvement here has a separate paper review and finite tests. It still requires knowing whether particular shapes occur in a longest play.

Consider [Three or Pair](Counting.md) with an unordered triple $Z$ of cost $t$ proposed as first move. In Three all arms have at least three vertices. In Pair exactly one is a singleton and the other two have at least three. Match the arms by a permutation and injective meet-preserving embeddings with moving roots. Play starts at total allowance $t$, increasing by one each turn. Let $T$ be a largest arm of $Z$, of size $n\ge6$. The other two arms, with multiplicity, form $Q$.

In any longest play with at least two moves, $Z$ opens the play exactly when **all three probes below are absent**. Each probe replaces $T$ by a tree with two more vertices, leaving $Q$ unchanged. The construction covers equal arm sizes. In particular it applies to every candidate at $t=844424930131967$.

## The three extensions

Let $U$ add a unary root and let $L$ add one leaf at the root. Write $T=U^a H$, stopping at the first branching root or a path on two vertices. The first two extensions are $U^2T$ and $L^2T$. Choose the third $R$ by the following rules.

* If $a=0$, put two unary vertices above a smallest child subtree of $T$, leaving the root intact.
* If $a=1$ and $H$ has exactly two children, distribute two new unary vertices above those children so both child subtrees reach size at least three. This is possible since their original sizes sum to $n-2\ge4$. Call the enlarged tree $H'$ and put $R=U H'$.
* Otherwise set $R=U^a L^2H$. Thus for an $n$-vertex path use $n-2$ unary vertices over a four-vertex star.

Each extension contains $T$. We will show that **any tree of size at least $n$ fitting two of them is $T$**, up to isomorphism.

## Intersections of the three sets of predecessors

A tree $B$ of size at least $n$ other than $T$ cannot fit $T$. If it fits $U^2T$, it has a unary root, because a branching root would have to enter $T$. If it fits $L^2T$, its root degree exceeds the degree of $T$. Indeed its root must hit the root, since each proper child subtree has size below $n$. At most two vertices go unused. Omitting two whole root children would require both to be leaves and every remaining vertex to be used, which restores $T$. Thus the degree increases. This proves the claim for the first two extensions.

**Branching root of $T$.** Each child in $R$ has size at most $n-2$. For the changed child use $\lfloor(n-1)/2\rfloor+2\le n-2$. Thus a predecessor of size at least $n$ must meet the root and have root degree between two and the degree of $T$, excluding both alternatives above.

**Unary stem outside the binary exception.** Suppose $B$ fits both $U^2T$ and $U^aL^2H$. Strip one unary root from each of the three trees, including $B$. This is legitimate because $U(C)\le U(D)$ implies $C\le D$, even when the root moves. The smaller source still fails to fit $U^{a-1}H$, since otherwise adding one unary root would give $B\le T$. Repeat $a$ times. The result would be a tree of size at least $|H|$ other than $H$ fitting both $U^2H$ and $L^2H$. The first two extensions argument works also for $|H|=2$.

For an intersection with $L^2T$, the root of $B$ must branch with degree two or three. It therefore descends through the entire unary stem of $R$. For $a\ge3$ the remaining tree is too small. For $a=2$ it has size $n$ and root degree at least four. For $a=1$ the degree of $H$ is at least three and $L^2H$ has size $n+1$. The image must contain the root and can miss at most one of at least five children. Both cases are impossible.

**Binary exception.** The two child subtrees of $H'$ have sizes between three and $n-3$. A common predecessor with $U^2T$ would have a unary root. Stripping one root leaves a tree of size at least $n-1$ fitting $U^2H$ but not $H$, hence unary again. Its child, of size at least $n-2$, cannot enter either child of $H'$. A common predecessor with $L^2T$ would have to branch at the root of $H'$ and therefore have degree two. In $L^2T$ one of these children must fit a leaf, forcing the other child to have size at least $n-2$. This is again impossible.

## Why the tests work for triples

Let $X,Y$ be the first two actual moves, of costs $t,t+1$. By [Second.selected](TreeThree/SecondShadow.lean), a cost-$(t+2)$ shape is absent exactly when it contains $X$ or $Y$.

A move with an arm larger than $n$ cannot block two probes. Such an arm would have to fit both enlarged trees. Also $Y$ must have such an arm to block even one probe, since it uses all but one vertex of the target. If $X$ has no larger arm and blocks one probe, it uses its whole deficit of two on the changed slot. Thus $X=Q\cup\{B\}$ with $|B|=n$. For every probe it blocks, $B$ must enter the changed slot. Indeed $X$ has one more arm containing $B$ than $Q$ does. The intersection property now says that blocking two probes forces $B=T$.

If $X\ne Z$, each of $X,Y$ can therefore block at most one probe, so at least one probe is present. If $X=Z$, all probes are blocked by construction. This proves the assertion without knowing $Y$.

## Checks and a failed choice

Stopping a path at a singleton instead of the two-vertex path fails. The resulting $U^{n-1}S_3$ and $U^2T$ both contain a path of size $n+1$. Here $S_3$ is a star of size three. The corrected stopping rule above avoids that collision.

Run `python3 -B tools/third_probe.py` to check the three intersections by one- and two-vertex pruning on every rooted unordered tree of sizes six through thirteen. The script makes a fixed choice of child and unary insertions. It checks trees, not the membership bits of a full optimum. [Searches, prior work and possible reviewers](PRIOR_ART.md#three-candidate-tests).
