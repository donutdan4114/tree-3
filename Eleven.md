# The eleventh tree and the next 844 trillion moves

In every longest play of uppercase TREE(3), turn eleven has the same shape once you know which of two trees was used on turn four. **From turn twelve onward, exactly 844,424,930,131,960 consecutive trees share a fixed frame with just one varying branch.** Those changing branches, in order, form a longest play of the one-colour game usually written $\mathrm{tree}(3)$.

![The two optimal openings. The last column has the blue-rooted pattern skipped on turn four, two green paths of size two and two green leaves.](paper/eleven.svg)

The diagram uses one consistent renaming of colours. Children are unordered. Each tree stands for all its vertex renamings. The formal statement uses embeddings in both directions. On finite trees these force equal size and isomorphism. [Eleven.optimal and layout](TreeThree/ElevenFinal.lean) start with an arbitrary optimum in the original three-colour game. The [two earlier openings](Nine.md) both attain the maximum. The [diagram program](tools/draw_eleven.py) checks the sizes and all earlier-to-later pairs shown.

## The block beginning on turn twelve

Call the four-vertex pattern passed over on turn four $z$. It is the path in the top row and the fork in the bottom row. A **side** is any other branch under the green root, besides the copy of $z$. A path of size two is an edge with its two vertices.

| Turn | What sits next to $z$ under the root |
| --- | --- |
| 10 | Five green leaves |
| 11 | Two green paths of size two and two green leaves |
| 12 through $11+w$ | Three green leaves and a varying green tree $X$ |
| Starting at $12+w$ | A separate block of unordered triples of green trees |

Here $w$ is the maximum length of a one-colour sequence with initial allowance four. The root, $z$ and three extra leaves cost eight vertices altogether. That leaves exactly four vertices for $X$ on turn twelve, five on turn thirteen, and so on. In this block the fixed branches can be cancelled from comparisons. An earlier frame fits into a later one exactly when its varying tree does.

Why must there be just one varying side? A green tree of size at least two contains an edge. Two such sides would admit the eleventh tree. The [one-side lemma](TreeThree/ElevenSingle.lean) treats the case of four singletons too. [QuadPhase.twelve](TreeThree/QuadPhaseLength.lean) transfers the maximum in both directions. [QuadPhase.optimal](TreeThree/QuadPhaseOptimal.lean) matches the actual moves of every optimal block, in order, with an optimal one-colour list.

## How long is the block?

The inequality $w\ge844{,}424{,}930{,}131{,}960$ appears in [Giroux, Theorem 8 and section 4.3](https://arxiv.org/pdf/2601.19658#page=4). We reproduce the number in [GreenStem.giroux](TreeThree/GreenStem.lean). The [matching upper bound](WeakOpening.md) now gives equality. [WeakIndexed.three](TreeThree/WeakIndexed.lean) states the result without using an optimization function.

The witness starts with a three-leaf star, then a root with a cherry and a leaf as children. Next come trees with exactly one fork. Code each by the number $a$ of vertices above the fork and arm lengths $1+b,1+c$ with $b\le c$. The size is $3+a+b+c$. At allowance six we have $a+b+c\le3$. Use the four stem lengths $3,2,1,0$ in that order, playing the [sorted-pair construction](TreeThree/SortedPairs.lean) at each length. The [four layers](TreeThree/GreenStemLevels.lean) give 422,212,465,065,976 trees. End with 422,212,465,065,982 paths in decreasing order of size. The two opening moves and the two counts sum to the stated bound. This calculation needs only the construction for the sorted pairs.

[WeakBlock.last](TreeThree/WeakBlock.lean) locates the nine-vertex frame with four leaves next to $z$. It fits every other frame in the block and could be appended if absent. It must therefore occur last. The triple game that follows is nonempty. A first triple below budget could be preceded by an enlargement, so its first move uses all available vertices. [WeakBlock.jump](TreeThree/WeakBlock.lean) gives the resulting consecutive sizes in the original game, using zero-based list indices.

| One-based turn | Total vertices |
| ---: | ---: |
| 844,424,930,131,971 | 9 |
| 844,424,930,131,972 | 844,424,930,131,972 |

## Why the opening is forced

The [turn-ten proof](Ten.md) gives an optimal block of frames with at least three green sides. After its first move only three or four sides remain possible. There are two obstacles to identifying the next tree. A triple might appear early. Even if the first quadruple were known, triples and quadruples might be interleaved.

### Delay the first triple

Suppose the first triple appears at turn $j$. Join its three sides below a new green root to make a marker $M$ with at most $j-4$ vertices. At most two sides of any later forest can contain $M$. Otherwise the first triple fits there. Set aside two sides covering all these exceptions. Pack all the others below a root beside $M$. Put each reserved side beside $M$ below its own root and add a unary parent. This gives three sides.

The [comparison proof](TreeThree/ElevenReplayCode.lean) shows that an embedding between codes forces an embedding of the original frames. The three markers and five new vertices cost at most $3(j-4)+5$ extra. Thus the whole list **after** the first triple can be [replayed as triples](TreeThree/ElevenReplay.lean) starting at $4j-6$.

We already have a legal [initial list](TreeThree/ElevenWarm.lean) with at least $2+w$ moves, all with at least four sides. None can fit a triple. If $j\le211{,}106{,}232{,}532{,}994$, that list reaches allowance $4j-6$ or more, so putting the replay after it would beat the optimum. [Eleven.late](TreeThree/ElevenFirst.lean) rules this out. This provisional estimate suffices to prove the separation without assuming the exact block length.

### Choose the quadruple

At turn eleven a quadruple has at most six vertices across four sides. The desired sizes are $2,2,1,1$. Every other choice embeds into a frame with three leaves and one three-vertex tree. The latter is either a path or a fork. All sides of later quadruples must avoid that tree. Avoiding the path leaves stars and avoiding the fork leaves paths. In either case size suffices to compare individual sides.

Sort the four sizes and subtract one from each. From turn twelve the resulting partition starts at total allowance three. [The partition estimate](TreeThree/ElevenQuadBound.lean) and [projection](TreeThree/ElevenQuad.lean) allow at most **23 further consecutive quadruples**. That is too short, whether the next move is a triple or the block ends. Thus turn eleven is forced.

### Exclude a return to four sides

The earlier coding costs too much for this step. Use a second code. Name the first triple's sides $A,B,C$ with $A$ shortest. Write $U(X)$ for a new unary parent and $G(X,Y)$ for a new green root with children $X,Y$.

- Replace each side $X$ of a later triple by $G(A,X)$.
- Replace a later quadruple with variable side $X$ by the triple $U^2(A), U^2(B), G(U(C),X)$.

The [mixed comparisons](TreeThree/QuadPhaseCode.lean) and [replay](TreeThree/QuadPhaseReplay.lean) use at most $j-2$ extra vertices per move. Suppose a later quadruple is too large to play at $j$. It contains the nine-vertex frame with four leaves. Prune between these trees to get $j-8$ moves, of sizes $j,j-1,\ldots,9$. They still avoid all earlier moves because they embed into the later quadruple. They cannot embed into any triple.

Now there is room for [seven more triples](TreeThree/QuadPhase.lean) before the replay. Add three unary parents to each of $A,B,C$ and vary the extra stem above $A$ from six down to zero. Even the largest fits because $j\ge23$. These seven avoid all forward comparisons with the replay. In total we have lengthened the play, a contradiction. Hence any later quadruple would have been affordable at the first triple. [Eleven.affordable and cut](TreeThree/ElevenPhase.lean) now apply the [strict exchange argument](TreeThree/Phase.lean) to separate the two parts in every optimum.

## What remains to evaluate

Let $Q(t)$ be the maximum length of a game of triples of one-colour trees. A move costs the sum of the three sizes. The first allowance is $t$ and increases by one per move. An embedding may permute the components. [QuadPhase.spec](TreeThree/QuadPhaseTriple.lean) proves that this maximum exists.

For the [green forest game](TreeThree/GreenForests.lean) beginning at total allowance five, [Eleven.forest](TreeThree/ElevenLength.lean) gives

$$
\ell=2+w+Q(7+w).
$$

The first two moves are turns ten and eleven. After the $w$ moves with one varying side the next turn is $12+w$. Remove the root and the four vertices of $z$ to get the triple allowance $7+w$.

Substituting the proved value of $w$ gives [WeakBlock.forest](TreeThree/WeakBlock.lean).

$$
\ell=844\,424\,930\,131\,962+Q(844\,424\,930\,131\,967).
$$

In the [notation of the previous reduction](Ten.md#what-remains-to-evaluate), put $x=5+\ell+b(10+\ell)$. Then [Eleven.formula](TreeThree/ElevenFinal.lean) gives $\mathrm{TREE}(3)=F(F(x)+7)-1$. The remaining maxima include the triple game, the two-side game and the games defining $F$. [WeakBlock.formula](TreeThree/WeakBlock.lean) substitutes the evaluated term throughout. Uppercase TREE(3) remains unresolved.

[Trio.length](TreeThree/TrioLength.lean) now splits the triple maximum into [three compulsory stages](Trio.md). Two more restricted maxima and another weak game replace that term. [Trio.sizes](TreeThree/TrioFinal.lean) records the corresponding jumps in the original game.
