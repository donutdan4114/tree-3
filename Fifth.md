# The fifth move and the long delay before a second four-vertex tree

**Lean result.** Once the fourth tree is chosen, the fifth tree is forced. In every longest TREE(3) play the two possibilities, up to renaming colours and vertices, are shown below. The [first three trees](Forced.md) are a red singleton, a blue edge and a blue root with two green leaves.

```text
   Turn 4      Turn 5             Turn 4       Turn 5

     B            B                  B             B
     |            |                  |             |
     G            G                  G             G
    / \           |                  |           / | \
   G   G          G                  G          G  G  G
                  |                  |
                  G                  G
                  |
                  G

      F followed by a path             L followed by a star
```

Here B denotes blue and G denotes green. The proof does not decide which column is better or whether they tie. The game has unordered children. Embeddings preserve labels and lowest common ancestors and can skip the target root.

## How long must the other fourth move wait?

Suppose the fourth tree is F. **Every tree from turn 5 through turn $H$ must contain L.** If the fourth tree is L, each must contain F. This refers to embeddings as a pattern. The other four-vertex tree as a whole move has to wait until at least turn $H$.

To specify $H$, use the restricted game in which every tree contains blue. Require every term to avoid the two patterns on turns 2 and 3 and both F and L. Call this family Safe. Let $M$ be the maximum number of consecutive Safe moves possible with an initial budget of 10 vertices, increasing by one per turn. Define

$$
T(0)=1,\qquad T(j+1)=2^{T(j)},\qquad H=T(M+6).
$$

This is a symbolic guarantee. [Ladder.enough](TreeThree/LadderDelay.lean) proves that $M$ alone is larger than the complete [HighFan guarantee](HighFan.md) for TREE(3). Hence even replacing $M$ by that earlier lower bound gives a valid, possibly weaker delay. The argument does not use the maximum for the original three-colour game as an input.

The waiting time has a simple explanation once the containment result is known. Playing the other fourth tree as a whole move would immediately forbid its occurrence inside every future tree. It cannot be played before $H$, since the next tree still has to contain it. An equally small tree containing the pattern would be isomorphic to it. By [insertion](TreeThree/MustPlay.lean), every legal alternative of size at most four still has to appear later. See [Fifth.bigger, late, other and delayThree](TreeThree/FifthDelay.lean) for the statements about the original history after a single global colour renaming.

## Why small Safe moves lose

Let $X$ be any Safe tree of at most $h$ vertices. After playing $X$, every future tree must avoid it. The following device transforms the suffix into a long Safe play. Its length advantage pays for throwing away the entire opening after turn 4.

A blue vertex can have at most one child and all its descendants are green. In Safe the child subtree is a green path with at most two vertices. A longer path would contain L, and branching would give F. Put $R_0=V_0=$ the path blue–green–green. For nonnegative $w$, let $R_{j+1}$ consist of a green root with $w+2$ copies of $R_j$. Use $w+4$ copies of $V_j$ to construct $V_{j+1}$. Every Safe tree with at most $w+3$ vertices embeds in $R_{w+3}$. At a green root there are at most $w+2$ child branches. Put them in distinct copies and repeat. A blue-rooted pattern fits already at level zero. [Ladder.holds and covers](TreeThree/LadderSmall.lean) verify this induction.

### The code for one level

Suppose a code for inputs avoiding $R_j$ yields Safe-compatible trees avoiding $V_j$ and reflects embeddings. Reflection means a comparison of outputs implies a comparison of the inputs. The base code simply retains the input. At the next level the input avoids $R_{j+1}$. Write $r=R_j$, $v=V_j$ and $b=w+2$.

1. At each green root, fewer than $b$ child branches contain $r$. Apply the current level recursively on those branches. Apply the preceding level to all other children.
2. Add copies of $v$ with a green parent so exactly $b$ branches contain $v$. At least one such filler is required.
3. Replace a blue root by a green root with $b+1$ copies of $v$, retaining its pure green payload as a separate child if present.

A current-level recursive output contains $v$ and is too large or too branched to enter any filler. A preceding-level output avoids $v$. An aligned match cannot send the $b+1$ active arms into $b$ arms. The reverse mismatch fails because a green filler has an extra vertex and cannot enter a bare copy of $v$. With equal counts, all active arms are occupied, so the two kinds of input child stay separate. A match below the root must enter a real recursive arm. These facts recover the original comparison. There are never $b+2$ arms containing $v$, and the children's codes also avoid the next marker. Thus the construction can be repeated.

The formalization proves the [branch alignment](TreeThree/Ladder.lean), [marker exclusion](TreeThree/LadderStep.lean), [reflection and cost](TreeThree/LadderReflect.lean) and [replay](TreeThree/LadderReplay.lean) for arbitrary width. It works directly at every root, including those with no active children.

### Paying for the replay

Set $w=h$. One coded move with original size $n$ costs at most $cn$ vertices, where $c=(2h+10)^{h+4}$. The recurrence starts with marker size 3 and multiplier 1. At each step the marker size $v$ and multiplier $a$ change to $1+(h+4)v$ and $a+1+(h+3)(v+1)$. [Ladder.billBound](TreeThree/LadderDelay.lean) bounds the sum of the two quantities plus one by $(2h+10)^{j+1}$ at level $j$.

For each original tree make $c$ copies of its code, with $c-1,c-2,\ldots,0$ extra green ancestors. The branching code cannot match a unary root, so the extra ancestors preserve reflection. Decreasing size rules out a forbidden match within one group. Each group gains exactly $c$ turns to pay for the next original vertex of allowance.

At $h=H$, the [one-branch opening](TreeThree/T5Wide.lean) lets us play ten preliminary moves and a branch game of length $K=M+w_1(M+9)$, where $w_1(x)$ denotes the one-colour maximum starting at budget $x+1$. [SafeCredit.extend](TreeThree/SafeCredit.lean) supplies this branch game and [BandTail.weakTower](TreeThree/BandTail.lean) gives $K\ge T(M+9)=2^{2^{2^H}}$. This pays for the first group of copies even when the old suffix began as late as $H+1$. In detail $c(H+2)\le 2^{2^{2^H}}$ by [Ladder.payable](TreeThree/LadderDelay.lean). The new prefix alone beats the discarded prefix. The replay covers every later term. This proves the strict loss in [Ladder.delay](TreeThree/LadderDelay.lean).

For turns 5 through 7, [a smaller fixed-width proof](TreeThree/LadderSmall.lean) already works with the [explicit preliminary sequence](T5.md) and 950,000,000 copies per source term. The fifth-move result uses that proof and is independent of the tower estimate.

## From containment to the fifth tree

The fifth tree must contain the other fourth pattern. If its root is green, its five-vertex allowance only leaves room for a green parent of that pattern. [T5Short.strict](TreeThree/T5Short.lean) rules this out by at least four turns in the restricted game. If its root is blue, the green payload must be a path after F or a star after L. In each case the largest permitted option has five vertices. That option must occur by insertion, so playing a smaller tree that embeds into it first is impossible. [Fifth.choice](TreeThree/Fifth.lean) and [Fifth.three](TreeThree/FifthFull.lean) verify this for the restricted game and for every longest TREE(3) play.

## Consequences for the unsolved length

Let $a$ and $b$ be the unrestricted maximum continuation lengths from turn 6 for the two pictured openings. Then $\mathrm{TREE}(3)=5+\max(a,b)$. [FifthClocks](TreeThree/FifthClocks.lean) shows that the same fourth choice wins or ties at every earlier phase endpoint as well. The two numbers are still unknown.

After turn 5, the green subtree of any blue vertex can have only 0, 1, 2 or 3 vertices. For a fixed opening its size determines its shape. [FourLabels](TreeThree/FourLabels.lean) gives the four sizes distinct labels and encodes each blue vertex and its entire payload by one terminal. This drops comparisons between unequal labels and can make the relaxed game longer. [FourInterval.bounds](TreeThree/FourInterval.lean) intersects the resulting upper estimate with the previous one. It proves a strictly higher lower endpoint and a weakly lower upper endpoint. [The spare-turn argument](ExtraCap.md) subsequently proves a strictly lower upper endpoint. See the [seventh-move guide](Seven.md) for the next two moves.

Run `. ./env.sh` and `lake build TreeThree.FifthDelay TreeThree.FourInterval` to check these results. The [repository audit](verification.txt) covers the main statements.
