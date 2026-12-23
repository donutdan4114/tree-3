# Smaller candidate constructions for the D versus E comparison

**Status.** These are earlier proposals. The [verified result](Single.md) uses a different set of codes. In particular, the Lean proof uses 61 copies for three cases and five for the other three. The estimates and 64-copy option below are preserved for comparison and have no independent verification.

D avoids $00$ and $0(1,1)$. E avoids $01$ and $000$. Every term has a zero. An E component rooted at a zero is a star of size $k\ge1$, possibly a singleton. All embeddings preserve meets, so distinct arms at a vertex have to use distinct arms at its image. Write $X$ for the discarded first E move of size four.

The proposal keeps the eight chain cases in WCompare. For the other six, it replaces the general hierarchy of binary lists with a fork, a chain ending in a fork, or a code of bounded height. A budget of 64 copies per move appears sufficient.

| $X$ | Proposed construction | First missing pattern used |
|---|---|---|
| J₁ $1(0,0,1)$ | One fork per sibling group | $1(0,0,0)$ |
| J₂ $1(0,1,1)$ | The same, with parent degrees marked | $1(0,0,0)$ |
| K₁ $1(00,1)$ | Binary chain ending in a fork, plus a separate terminal case | $1011$ |
| K₂ $1(0,11)$ | Retain the upper chain, encode its last subtree | $1(0,0,0)$ |
| L₁ $11(0,1)$ | Retain the root and pure branches, encode all other branches together | $1(0,0,0)$ |
| L₂ $1(1,10)$ | One fork per sibling group, with a marked endpoint | $1(0,0,0)$ |

## Why simpler attempts need care

* A green leaf (a vertex labelled 1) of the missing E pattern may be faked by a green vertex introduced below a zero. For instance $1(0,0,00)$ avoids $1(0,0,1)$, yet replacing the final $00$ by $01$ creates that pattern. Requiring a green vertex above a zero or a branching green vertex can repair the implication for an individual witness. In the chain construction these two tests generally use up the available turns 5 and 6 with no spare vertices for extensions. This alone gives no long preliminary sequence.
* In a grouping construction with no parent check, the package can land farther down its assigned branch while its parent's image stays above. If two zero components originally met at the parent, expanding their images at the lower attachment changes that meet. This is why the J₂ degree argument and L₂ endpoint marker matter.
* A naive package for one component, consisting only of a zero and a chain, cannot safely receive arbitrary unary padding. The padding could be counted as part of the component. Two fixed extra arms force an actual branching vertex.
* For K₁ it is tempting to keep every 1 and group only the bottom components. Then $1(01,1)$ is absent, but the two-fork obstruction below a zero needs at least six vertices. This leaves a gap on turn 5 in the proposed schedule. The construction below puts the entire chain inside the package, so that $101$ is absent instead.
* K₂ retains a chain above its package, so it **can** contain $101$. Its preliminary terms must use the unique-zero condition. The K₁ schedule would fail here.

## One fork for a nonempty collection of sizes

Let $F(S)$ be a green root with one green chain arm of length $k$ for each $k\in S$, and two extra arms of length one. Here $S$ is a multiset. A package $Z(S)$ is a zero with sole child $F(S)$. It has $4+\sum_{k\in S}k$ vertices. We may insert unary green padding on that edge.

The fork must hit the target fork because it is the only branching vertex at or below the target zero. Matching arms gives an injection of their lengths into weakly larger target lengths. Delete the two extra units on each side. If a genuine source arm used an extra unit, it had length one, and it can take an unused genuine target arm after the two source units are deleted. Thus the sizes themselves inject. Conversely an injection of sizes gives embeddings of the original stars, with each center mapped to the target center. All pure zero trees of size $k$ in J₁, J₂ and L₂ use $Z(\{k\})$.

### J₁ and J₂

At each green vertex group all its immediate zero children, if any, in one $Z(S)$. Give each original green leaf the shape $1(1,1(1,1))$ with the original vertex at the top. A green leaf now needs two strictly comparable branching vertices, impossible inside a package or at a dummy leaf. The remaining original green vertices lie above such a protected leaf or a zero. Thus all original green vertices have original green images.

For J₁, a parent carrying two or more original zero children cannot have a green child. Move its image down to the parent of its target package. This stays within the assigned branch of each ancestor and no other retained image lies below that source parent. All moved parents are pairwise incomparable. Single-component packages can skip intermediate vertices, since only one original child is expanded. No coded vertex has two zero-bearing arms and any third arm. Indeed at most one arm is an immediate package. In any proposed triple, a third pure green arm already witnesses the missing $X$, and if all three contain zeros at least one starts with an original green vertex. Hence both $1(0,0,0)$ and $1(0,0,1)$ are absent.

For J₂ use the two degree markers of WCompare. A parent carrying a package has at most one original green child. If this child has a zero below it, add one dummy green leaf to give degree three. Otherwise add dummy leaves to give degree four. A vertex without a package but with a zero below it has at most two children, since three green children would supply $X$. Degree three with two zero-bearing arms forces the first type. Degree at least four with a zero below forces the second type. At the first type, the mixed branch cannot enter a package because it contains a green vertex above a zero. At both types the package must therefore match immediately. The codes avoid $1(0,0,0)$, $1(0,0,11)$ and $1(0,0,1,1)$. The only possible third arm beside two zero-bearing arms is a single dummy leaf.

### L₂

The mixed green vertices form a chain. Every vertex before the last has a continuing mixed child and no other green child, by avoidance of $1(1,10)$. At each vertex group any immediate zero children into one $Z(S)$. Keep all pure green branches at the last vertex without modification. This endpoint has a nonempty package. Add one terminal zero and one dummy green leaf there.

The endpoint is the only vertex of degree at least three having a zero descendant. It must hit the target endpoint. The package must use the nonterminal zero, so the terminal zero occupies the other zero-bearing arm. The pure green branches now match among themselves, up to the dummy leaf on each side. Cancel the dummy leaves by the same exchange as for unit arms. At every earlier vertex with a package the continuing chain must take the corresponding continuing branch, since it contains a green vertex above a zero. This forces the package at the matched parent. The chain order and all the original meets are then recovered. A mixed code needs a green vertex above a zero and cannot enter a pure code. In the other direction a package cannot enter the terminal zero.

Every L₂ code avoids $1(0,0,0)$ and $1(10,10)$. No vertex of degree at least three has a mixed child, so $1(0,10,1)$ is absent as well.

## K₁ with a single chain inside the package

Set aside mixed trees in which all zeros are terminal. Keep the original tree and give each original green leaf two green leaf children. Extra green leaves at the root can now be used for repetition without capturing any original vertex.

In each remaining mixed tree take a nonsingleton zero component. All green vertices must be comparable with its center, since an incomparable green would give $X=1(00,1)$ at their meet. Thus the green vertices form one chain, and every nonsingleton component is attached to its last vertex. Let $S$ consist of all component sizes at the last vertex. For each preceding vertex let $d$ be its number of immediate singleton zero children.

Put one zero at the root. Its payload ends in $F(S)$. Prepend one binary green node per original green vertex in top-to-bottom order, each with one continuation arm and one green chain arm. Give the preceding vertices arm length $1+d$, and the final vertex arm length one. A pure tree of size $k$ uses $Z(\{k\})$, with no binary nodes.

The unique vertex of degree at least three forces the terminal forks to match. The preceding binary nodes must map in order to preceding binary nodes. The arm lengths give the required inequalities on singleton counts. If the source last node matched before the target last node, reassign it to the target last node when reconstructing the original embedding. No later chain node depends on that choice, and the terminal fork supplies the endpoint components. A pure source can use a sufficiently large endpoint component. A mixed source needs a binary node strictly above the terminal fork, which a pure target lacks.

The set-aside trees have a green vertex above a zero and no nonterminal zero. Root packages have a nonterminal zero and no green vertex above it. This excludes both cross-comparisons. Every code avoids $101$ and no zero has two comparable green vertices of degree at least three below it.

## A fixed-height code for K₂ and L₁

For a 0/1-tree of edge height at most $h\le3$, define an all-green code $C_h$ with edge height exactly $H_h=4+2h$. The root has two children.

* A marker is a three-vertex chain for 0 or a three-vertex fork for 1.
* A payload vertex has a sentinel chain of $H_h-1$ vertices as one arm, and one $C_{h-1}$ arm for each original child. At $h=0$ there are no original children.

The sentinel reaches depth $H_h$. At equal parameters the two code roots must match by height. The payload cannot enter the marker because its height is at least three. The markers have equal size and distinct shapes, forcing the same label. A child code has a binary root, so it cannot enter the sentinel. Recursion gives a root-preserving embedding of the labelled original trees with immediate children mapped to distinct immediate children. This stronger property matters for the synthetic records below. Unary padding before the whole code leaves reflection intact, since the code root is binary. Each original vertex costs $H_h+4\le14$ vertices at its own parameter.

### K₂

At a green vertex with a zero below it, every pure green child subtree is a leaf. Otherwise that subtree and a zero from another branch give $1(0,11)$. Follow the unique zero-bearing child while it exists uniquely and is green. At the stopping vertex a green zero-bearing child can have no green descendant, since there is then another zero-bearing branch. Therefore the entire stopping subtree has height at most three.

Keep the preceding green chain and its side leaves. Replace the stopping subtree by a single zero with child $C_3$ of that subtree. A pure zero tree is encoded by a single zero with child $C_3$ of the whole tree. In every case the zero is unique. Its strict ancestors must map in order to strict ancestors of the target zero. Their leaves must use distinct side leaves because the continuing branch is occupied. The original stopping subtree is recovered by the fixed-height lemma. A pure stopping record and a mixed stopping record have different root labels.

### L₁

Keep the mixed root and its pure green child subtrees. Every remaining child branch has a chain of $a$ green vertices ending at a nonempty forest of zero stars. Indeed, an incomparable green and zero in the same child branch would give $11(0,1)$ at their meet and a strict ancestor. A direct zero child is represented with $a=0$ and a single star.

Represent each such branch by a synthetic green node carrying $a$ green leaf children and the original zero stars. Put all these nodes under a synthetic green root. The resulting tree has height at most three. Code it by $C_3$ below one zero attached to the retained root. For a pure tree of size $k$, use a root package with just one synthetic record, $a=0$ and a size-$k$ star.

In mixed codes the unique zero has one strict ancestor, forcing root match. The package occupies its own arm, so no original pure branch can be lost there. Immediate-child reflection for the synthetic tree gives distinct target branches, weakly increasing $a$, and injections of star sizes. When $a>0$ match the last original green vertex to the last target green vertex and fit the preceding chain above it. For $a=0$ use the indicated star. Mixed into pure is impossible, and pure into mixed has a star of sufficient size.

## Checking the preliminary budget

Here $z=0$, $v=01$, $o=1$, $R=01(1,1(1,1))$. In a child list $o^j$ means $j$ distinct green leaf children. A range of $j$ runs downwards, one move per value. All terms in the following table have a green vertex above a zero.

| Case | Turns | Terms, in order |
|---|---|---|
| J₁ | 4–10 | $1(z,z,z)$, $1(z,z,11)$, $1(v,v,o)$, $1(z,v,o^j)$ for $j=3,2,1$, $1(z,z,o)$ |
| J₂ | 4–10 | $1(z,z,z)$, $1(z,z,11)$, $1(z,z,o,o,o)$, $1(z,z,o,o)$, $1(z,R)$, $11R$, $1R$ |
| L₂ | 4–9 | $1(0,0,0)$, $1(10,10)$, $11(0,10,1)$, $1(0,10,11)$, $1(0,10,1,1)$, $1(0,10,1)$ |
| K₁ | 4–19 | $1011$, $11101$, $11(v,11)$, $11(v,o^j)$ for $j=3,\ldots,0$, $1(v,o^j)$ for $j=8,\ldots,0$ |
| K₂ and L₁ | 4–19 | $1(z,z,z)$, $1(v,v)$, $1111(z,z)$, $111(z,z,11)$, $111(z,z,o^j)$ for $j=3,\ldots,0$, $11(z,z,o^j)$ for $j=8,\ldots,1$ |

The first J list decreases in zero count, presence of a separate two-vertex green arm, number of nonterminal zeros, then spare leaves. In J₂ the first four terms require at least three arms at the same parent. The last three all contain $R$, which needs two branching vertices below a zero. They decrease in zero count and then zero depth. In L₂ the first two terms require three zero-bearing arms or two mixed arms. The next term requires a nonroot branching vertex, then the remaining terms decrease in side-arm length and count. The K₁ list decreases in tail length below the zero, zero depth and side forest. The unique-zero cases start with three zeros, then two nonterminal zeros, then two terminal zeros of decreasing depth with decreasing side forest at fixed depth.

For J₁, J₂ and L₂ next use a zero above a green fork. One arm is a chain of length $a$ and the other is a green fork with chain arms of lengths $b\le c$. All lengths are positive. The size is $q+a+b+c$ with $q=3$. The two branching vertices must match in order, so comparison is exactly componentwise. Such a tree cannot enter a one-fork package.

For K₁, K₂ and L₁ give each of those two forks one extra unit arm and require $c\ge10$. Now $q=5$. Cancelling the unit arms gives the same reflection. Two ternary vertices exclude the K₁ codes. The green subtree has height at least $1+c>10$, excluding the fixed-height packages because its top fork cannot enter the unary padding. All these terms have no green vertex above a zero, excluding every earlier preliminary term.

Set $m=1$ for $q=3$ and $m=10$ for $q=5$. Run $a=3,2,1$. At entry turn $t$ to an $a$ block, let $b$ run down from

$$
\min\left(\left\lfloor\frac{t-q-a}{2}\right\rfloor,\ t-q-a-m\right)
$$

to one. At entry turn $s$ to a pair $(a,b)$ run $c$ down from $s-q-a-b$ to $\max(b,m)$. Every term fits by construction. Each completed pair advances the turn to $2s-q-a-b-\max(b,m)+1$. Stop at the first completed pair reaching turn 383 or later.

| Start | $q$ | Next turn after $a=3$ | After $a=2$ | First sufficient next turn |
|---|---|---|---|---|
| 10 | 3 | 15 | 98 | 465 at $(1,41)$ |
| 11 | 3 | 19 | 386 | 386 at $(2,1)$ |
| 20 | 5 | 24 | 271 | 385 at $(1,128)$ |

### Size estimates and repetitions

An input of size $n\ge1$ appears to cost at most $64n$ vertices before padding.

* The one-fork codes spend four extra vertices per package, at most four per protected leaf and at most three per marked parent, plus at most two at the L₂ endpoint. There are at most $n$ of each.
* The K₁ chain uses two vertices per original green vertex, plus the singleton counts and $4+\sum S$ at the end. Protected terminal-only codes cost at most $3n$.
* K₂ costs at most $n+1+14n$. For L₁ the synthetic tree has at most $2n+1$ vertices in the mixed case and $n+2$ in the pure case. Both are at most $3n$. The whole L₁ code thus costs at most $n+1+42n$.

Take 64 copies of each remaining E term in order, with 63 down to zero unary green vertices before one chosen package payload. In K₁ terminal-only codes use that many green leaves at the root instead. The decreasing sizes preclude comparison within a block. The intended reflection arguments apply independently of either padding value. The term from original turn $5+i$ costs at most $64(5+i)+63=383+64i$, within budget.

### Limited checks

Run `python3 tools/packages_experiment.py` with Python 3.10 or newer. The [standard-library checker](tools/packages_experiment.py) found 208 E trees up to isomorphism with one through six vertices. After excluding each $X$ separately, the counts in table order were 163, 163, 165, 145, 146 and 149. Testing padding lengths zero and two gave 579,620 ordered pairs of codes within their respective cases. No pair contradicted reflection. The test also checked D membership, size estimates, the short preliminary lists and exclusion of their terms and the minimal two-fork obstruction from each code. It used recursive matching of children to distinct target arms, allowing the top vertex to move. These are finite sanity checks only.

The remaining work is to verify the constructions and reflection, particularly the parent moves and dummy-arm cancellation, and check their integration with the finite-meet model. The recurrence is only an arithmetic check on a proposed prelude. Even a full proof of this comparison would select an opening for W while leaving the value of its remaining game unknown.
