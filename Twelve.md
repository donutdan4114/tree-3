# The twelfth move is forced

**The first varying green tree has to be a root with three leaf children.** This four-vertex tree is the star in the highlighted column. The rest of the frame consists of the green root, the pattern omitted on turn four, and three green leaves.

![Two rows through turn twelve. Each last tree has a three-leaf star next to the unused blue-rooted shape and three leaves.](paper/twelve.svg)

[**Twelve.optimal**](TreeThree/Twelve.lean) proves the claim for every legal sequence of length TREE(3), under a single renaming of the colours. [Both rows occur](TreeThree/TwinFinal.lean). The [diagram generator](tools/draw_twelve.py) also checks that the trees have the stated sizes and that none embeds into a later tree in the same row.

## The comparison that decides turn twelve

By the [previous theorem](Eleven.md), the changing side of the frame must play a longest one-colour game with four vertices available at the start. Its length is lowercase $\mathrm{tree}(3)$. Here two inequalities suffice.

| First move of the one-colour game | Length including that move | Lean proof |
| --- | ---: | --- |
| Three-leaf star | At least 844,424,930,131,960 is attainable | [GreenStem.giroux](TreeThree/GreenStem.lean) |
| Any other tree, including smaller trees | At most 196,604 | [Twelve.weakFirst](TreeThree/Twelve.lean) |

The first row reproduces [Giroux’s numerical lower bound](https://arxiv.org/pdf/2601.19658#page=4). The large gap forces the star. The upper bound in the second row applies **only** to plays starting without that star. We have no reason to expect it to be sharp.

## Turn trees into partitions

A partition is a collection of positive row lengths. Its weight is their sum. A partition fits in another when we can match its rows to distinct rows at least as long.

Every nonstar tree of size at most four embeds into one of three other four-vertex shapes. All later trees must avoid that larger shape. In each case we can record a partition of weight one less than the size of the tree. If one partition fits another, the original trees admit an embedding. This direction is enough to transfer an upper bound.

| Shape to avoid | Consequence | Row lengths |
| --- | --- | --- |
| Four-vertex path | Height is at most three vertices. Each child of the root carries a star, possibly just a leaf. | Sizes of those stars |
| Unary parent above a two-leaf fork | No vertex below the root can branch. | Sizes of the path branches |
| Fork with branch sizes one and two | Every branching vertex has only leaves below it. | For a stem of $a$ edges above a star with $b\ge1$ leaves, take one row of length $a+1$ and $b-1$ further rows of length one. |

In the last case a path of at least two vertices uses $b=1$. A singleton maps to the empty diagram. Comparing the row lengths compares the stem lengths and the numbers of leaves. See the [initial classification](TreeThree/StarFirstBase.lean), [stem case](TreeThree/StarFirstHook.lean) and [transfer of arbitrary lists](TreeThree/StarFirst.lean). The second tree has budget five, so the partition game starts at weight four.

## Why the partition game is short

Enlarge its first partition to weight four. This preserves legality since any subsequent diagram containing the larger one would contain the smaller one. Transposing a diagram exchanges rows and columns, preserving weight and containment. Up to transposition the five weight-four shapes reduce to three cases.

For the remaining list, starting at weight five, use at most fifteen groups. Within a group there is a single nonnegative rank, bounded by the current allowance, that must strictly decrease. The groups can interleave.

- **Four rows of one.** At most three rows survive. Pad by zeros and write $x\le y\le z$. If the first triple has $x=0$, then $y<5$ throughout. Otherwise a later triple with $y\ge5$ would dominate the first. There are at most fifteen choices of $(x,y)$ and the rank is $z$.

  If the first triple is positive it is $(1,p,q)$ with $p\le2$ and $q\le3$. Every positive triple has $y\le2$. For $p=1$ the later positive triples have $z<q$ and there are at most four of them. For $p=2$ we have $q=2$, forcing the later positive triples to have $x=y=1$. If the second triple is positive its last entry is at most four and decreases along that group. Either way there are at most five initial positive triples. The first triple with a zero, if any, therefore has cost at most ten. All zero triples have $y<10$. Ten groups for these and three for the positive triples suffice.
- **Rows of three and one.** The surviving diagrams have width at most two or just one row. Long single rows form one decreasing group. There can be at most six of them before the first diagram of width at most two, which therefore has cost at most eleven. For narrow diagrams group by the shorter column height, at most eleven, and rank by the taller one.
- **Two rows of two.** All survivors are hooks or empty. First row and first column lengths determine containment. At least one of these lengths is at most five, or the diagram would contain the first survivor. Fix that dimension and its value from zero to five. The remaining dimension gives the rank.

Order the occupied groups by first appearance. If the earlier groups contain $m$ moves in all, the next group starts at rank at most $5+m$. It contributes at most $6+m$ moves. Thus $6+m$ can at most double per group. There are at most $6\cdot 2^{15}-6=196{,}602$ moves after the first partition. Add one for that partition and one for the original nonstar move.

The formal proof uses [row and column comparisons](TreeThree/YoungProfiles.lean), [bounds for interleaved groups](TreeThree/YoungLines.lean), [three-row estimates](TreeThree/YoungTriple.lean) and [Young.bound](TreeThree/Young.lean). [Twelve.choose](TreeThree/Twelve.lean) transports the conclusion back to the changing side.

## Where the block ends

The proof of turn twelve uses only the two checked inequalities above. The [matching upper bound](WeakOpening.md) now also gives the exact duration of the one-colour game. [WeakBlock.jump](TreeThree/WeakBlock.lean) fixes the last turn of the block at 844,424,930,131,971, with nine vertices. Its successor uses all 844,424,930,131,972 vertices. The following [game of triples](Eleven.md#what-remains-to-evaluate) remains unevaluated.
