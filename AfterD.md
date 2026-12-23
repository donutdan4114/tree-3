# Two candidate fourth moves after D

**Status.** [DTwo.gap and DTwo.tree](TreeThree/DTwo.lean) prove the reduction to two, and [Forced.three](TreeThree/Forced.lean) covers every optimal play. [The proof guide](Forced.md#what-happened-to-the-thirteen-alternatives) distinguishes the verified codes from the original proposals below. These finite experiments remain useful as an independent check of the earlier designs.

After $00$ and $0(1,1)$, the zeros are pairwise incomparable and each has at most one child. Thus every nonterminal zero has one child carrying an arbitrary all-1 tree. Call such a zero a **mark** and call vertices of colour 1 green. Write $L(X)$ for the maximum number of moves from turn 5 avoiding the two opening patterns and $X$. Set $F=01(1,1)$.

The verified reduction is

$$
P_4(D) = 1+\max\{L(F),L(0111)\},
\qquad L(F)\ \ge\ 126+22L(X)
$$

for every other full-size fourth move $X$. Here $P_4(D)$ counts moves starting on turn 4. No comparison between the two surviving lengths is established.

## Enumeration

The four unlabelled rooted shapes of order four are the path, a three-leaf star, a unary root over a fork and a fork with one extended arm. Use both colours, require a 0, and reject comparable zeros or a zero with two child branches. This gives the following complete list. The final column counts the size-five D trees excluded by the move, out of 48. It is descriptive only.

| Class | Fourth moves | Excluded at size five, in order |
|---|---|---|
| Surviving candidates | $01(1,1)$, $0111$ | 4, 4 |
| Short tails | $1011$ | 5 |
| Siblings | $1101$, $1110$, $11(0,0)$, $11(0,1)$ | 6, 8, 7, 10 |
| Siblings | $1(0,01)$, $1(0,10)$, $1(0,11)$, $1(01,1)$, $1(1,10)$ | 7, 9, 11, 8, 10 |
| Binary | $1(0,0,0)$, $1(0,0,1)$, $1(0,1,1)$ | 5, 8, 8 |

There are 1, 2 and 5 smaller choices of sizes one, two and three, respectively. None can begin a longest continuation in the colour game. Prepend 1s above such a tree to reach size four and insert that extension immediately before the original move. All subsequent terms still fit. Any embedding of the extension into a later term would give one of the original by composition.

## A common preliminary play

Write $V=01$, $U=011$. All codes below belong to D and avoid both $F$ and $0111$. Equivalently, below each zero there is only a chain of at most two ones. The preliminary moves each contain $F$ or $0111$.

| Turns | Moves |
|---|---|
| 4–9 | $F$, $01111$, $110111$, $1(0111,V)$, $1(0111,111)$, $1(0111,11)$ |
| 10–129 | $1(0111,0^b,1^c)$, where exponents here mean separate leaf children |
| 130 | $0111$ |

Run $b=5,4,\ldots,0$. At entry turn $t$ to a block, run $c=t-5-b$ down to zero. The entry turns are $10,11,14,21,36,67$ and the next turn is 130. The first terms require in succession a fork below a zero, a longer tail, a deeper zero, two nonterminal zeros and progressively longer side chains than those available later. In the middle blocks the sole long zero arm is forced. First zero count, then size decreases. The last term has no 1 above its zero. Every listed term fits.

For an original term of size $n$ the codes below cost at most $22n$ before padding. Give each code $d$ extra terminal zero children at its green root, in order $d=21,20,\ldots,0$. Sizes decrease within the block. The first copy of the term from turn $5+i$ costs at most $22(5+i)+21=131+22i$, exactly the available budget. In each construction a comparison of any two copies implies a comparison of the inputs. Hence a suffix of length $m$ gives $127+22m$ moves beginning with $F$, proving the claimed inequality.

The arguments use two elementary facts. When the root matches, distinct source arms have to use distinct target arms because their meet is the root. Also, if a marker has a prescribed number of strict ancestors on both sides, the entire chain of ancestors must match in order. Roots may move unless forced by such an argument.

## Short tails

The remaining construction sections preserve the original drafts. See [DShort](TreeThree/DShort.lean), [DSib](TreeThree/DSib.lean) and [DBin](TreeThree/DBin.lean) for the formal variants.

After $1011$, a green-rooted tree $T$ has at most one vertex below any zero. Give it a new green root with $T$ as one child and 22 terminal zeros as other children. For a zero-rooted tree $0(A)$ use $1(U,A)$, omitting $A$ for a singleton input. Here and below $A$ is all green.

The first kind has at least 23 zeros. The second has at most 22 including padding, and requires $U$, absent from the first kind. Within the first kind the original $T$ must enter the other original since it cannot enter a dummy zero. Within the second kind the sole $U$ forces root match and occupies that arm, so any green payload must use a target payload. Costs are at most $n+23$ for $n\ge2$ in the first kind and $n+3$ in the second.

## Siblings

For each of the nine listed exclusions, **within any one child branch of the root, all marks are siblings**. To see this, suppose two marks in a branch have different parents. Their green meet has a green strict ancestor. One arm has an intermediate green vertex before the mark. Each mark has a green descendant. These vertices witness every pattern in the siblings class, using the intermediate green vertex for $1(0,10)$ and using the two greens in that arm for $1(0,11)$. The deeper mark has three green ancestors, giving $1110$. This proves the assertion for each exclusion individually.

For a green-rooted input partition its child branches into those without marks, direct marked children $0(A)$ and green-rooted branches $H$ containing marks. Make a green root with the following children.

* One green vertex with two $U$ arms and all the original branches without marks.
* One green vertex with three $U$ arms and all the payloads $A$ of the direct marked children.
* One transformed branch per $H$. At the common parent $p$ of its marks, replace all children $0(A_j)$ by two arms, $V$ and $1(V,V,A_1,\ldots,A_r)$. Keep the rest of $H$ unchanged.

Both of the first two children are present even for empty collections. For a zero-rooted input use instead $1(U,U,U,U,A)$, again omitting a missing payload.

In the green-rooted codes every $U$ occurs with its zero at depth two, forcing the root and the two special children. The child with three $U$ arms cannot use the one with two. This occupies all $U$ arms at each, so unmarked branches and direct payloads match separately. Each transformed $H$ must use its own target $H$ since the remaining padding leaves cannot take it.

Within such a branch the image of $p$ is forced. It has two arms carrying $V$, one of which itself contains a fork with two $V$ arms. The only candidate is the target $p$. The inner fork and the separate $V$ arm must then match as well. Thus payloads inject among payloads, and untouched branches remain in distinct untouched arms. Restore the removed zero parents at the matched payloads. The original sibling meets and those with the rest of the branch are preserved.

A zero-rooted input's code needs four $U$ arms at one vertex, unavailable in the green-rooted codes. Conversely its own $U$ occurrences are too shallow. Between these codes the four markers force the roots and leave only a possible payload comparison. The two special children cost 17 vertices beyond their data, and a transformed branch adds at most six. Thus the green-rooted cost is at most $7n+17$ for $n\ge2$. A zero-rooted input costs $n+12$.

## Binary

For each star exclusion **at most two child branches at any vertex contain marks**. Three would witness the excluded star, since each of those branches supplies either colour.

Encode a zero-rooted term, or any marked subtree $0(A)$, by $1(V,V,V,V,A)$, omitting a missing payload. Call this a marked code. For a green-rooted term keep the root and recursively encode just those green descendants above marks, along with the marks themselves. At a retained green vertex create exactly three arms as follows.

* Use the recursively encoded mark-bearing children, and fill their count out to two with copies of $1(V,V)$.
* Use one green child with a single $U$ arm and all the original child subtrees containing no mark, unchanged.

Apply the same rule at a green root with no marks. Only the overall root gets padding. A marked code adds eight vertices to its input. At a retained green vertex the local cost is at most $1+2\cdot5+4=15$ vertices, so the total is at most $15n$.

A marked code needs four arms carrying $V$. Only a marked code can supply that. Its four markers occupy all the marker arms, and the all-green payload, if any, must use a payload. A retained green vertex needs three arms carrying $V$ and a copy of $U$ somewhere below it. Only a retained green vertex qualifies. The two recursive or filler arms each contain a fork with two $V$ arms. They must take the two corresponding arms, since the remaining arm has only one mark. A real recursive code cannot enter a filler since it requires three or four such arms. The remaining child has its $U$ at depth one, forcing its root and consuming the marker. Its original children now match among original children. A match that skips retained vertices simply skips the same ancestors in the original. These checks recover the original comparison recursively.

## Why the remaining pair needs a different idea

The survivors of $F$ have chains below zeros. The survivors of $0111$ have stars below zeros, with the star centre the unique child of a nonterminal zero. Replacing each such chain by the star with the same number of vertices gives a size-preserving bijection. It need not preserve comparisons when an unrelated green branch enters a payload.

There is a stronger obstruction to **any** size-nonincreasing, comparison-reflecting map in either direction on these two entire families. On isomorphism types such a map is injective, since equality of images would give comparisons in both directions. Equal finite counts through each size force a bijection at every size. In each family there are 44 survivors of size five, 142 of size six, and exactly 418 embedding pairs between these sizes. Reflection and equal edge counts would give a bipartite graph isomorphism. Yet the multisets of size-six extension counts for the size-five trees differ. After common entries cancel, the $F$ side has 11 and 14, and the $0111$ side has 12 and 13. Thus no such map exists.

The [adjacent-size calculation](Payload.md) explains the edge changes by counting vertex orbits. A next comparison could condition on the fifth move and allow several copies of each subsequent term. The obstruction above only rules out one uniform map with no extra budget.

## Checks

Run `python3 tools/after_d.py` with Python 3.10 or newer. The [checker](tools/after_d.py) compares the fourth-move classification against a direct search over meet-preserving injections, verifies all 127 preliminary moves, and tests code membership and size on all applicable inputs through size eight. The 140,370 ordered pairs of inputs through size six use the smallest source padding and largest target padding. By composition this covers every smaller padding difference. These checks do not verify the constructions for arbitrary input sizes.
