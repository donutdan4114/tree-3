# A compulsory division of the first unresolved block

**24 December 2026 UTC.** We can now optimize two games separately. Every longest play finishes the first game before taking a single move from the second. The first game has one distinguished tree and an unordered pair. Its final move is known. [Lean proves both the order and the length equation](TreeThree/MarkedLength.lean).

## The two games

Use the first of the [six compulsory blocks](Fusion.md#six-compulsory-blocks). The allowance counts only the three variable arms. Each is a rooted one-colour tree of at least three vertices. An earlier triple must never embed in a later one. Pair the arms bijectively and embed each by an injective map preserving pairwise meets. Roots can move down. Siblings are unordered.

Put $m=2^{48}-1$ and $t=3m+2=844424930131967$. Start at $t$ and add one vertex to the total allowance after each move. The stars $A,E,Z$ have $m,m+1,m+2$ vertices respectively. Extend one leaf of $A$ by an edge to form $Y$. An arm is **marked** if it receives $E$ or $Y$. Write triples without regard to order.

After the forced $AEE$ and $YYY$, play the following games in order.

| Game | Starting allowance | Legal shapes | Maximum length |
| --- | --- | --- | --- |
| Product | $t+2$ | One arm receives $E$ and misses $Y$. Each of the other two receives $Y$ and misses $E$. | $M$ |
| Remainder | $t+2+M$ | At least one arm is unmarked. The triple avoids $AEE$. | $N$ |

The first game [starts with $ZYY$](ThirdStar.md) and ends with $EYY$. The second game has no constraint from the detailed history of the first. The starting allowance carries all the information it needs. For the maximum $Q(t)$ of the whole block, [MarkedCut.length](TreeThree/MarkedLength.lean) gives

$$
\boxed{Q(t)=2+M+N},\qquad M+1\ge 2^{999t}.
$$

The designated arm of the first game must go to the designated arm in any comparison. This leaves an unordered pair comparison on the two remaining arms. All three share the allowance. Optimizing the three arms separately would ignore this constraint. [MarkedCut.product and order](TreeThree/MarkedProduct.lean) justify precisely the product above. Indeed, two arms receiving $E$ let $AEE$ in, while three receiving $Y$ let $YYY$ in. This forces the indicated division among marked arms. Conversely those arms exclude both earlier triples.

$EYY$ fits every product move and costs $t+1$. An optimal product must include it or one could append it. It must be last. The [earlier delay](TreeThree/JointThird.lean) applied to this particular triple gives the inequality. [MarkedCut.stages](TreeThree/MarkedLength.lean) applies to **every** longest play. To use it for TREE(3), take the optimal Three list provided by [StarBridge.block](TreeThree/StarBridge.lean).

## Why interleaving cannot help

The main difficulty is the growing allowance. A marked triple played later might be too expensive to move forward. We show that at the first unmarked triple every still available fully marked triple is already affordable.

Remove $AEE$. The remaining eligibility condition is to avoid $AEE$. Consider the first unmarked triple $y$ at allowance $s$. [MarkedCut.atCut](TreeThree/MarkedSplit.lean) gives $s\ge2t$ and excludes $YYY$ from embedding into any subsequent term. The earlier triples since $AEE$ are fully marked, so none enters any unmarked term. Write $[T,V]$ for a root over two children and $U(T)$ for a unary parent.

1. **All arms of $y$ receive $A$.** Otherwise insert the triples $(A,A,[A,W])$ using a [one-colour play](TreeThree/MarkedPay.lean) for $W$ starting at $\lfloor s/3\rfloor$. They fit immediately and give at least $2^{1000s}$ moves. Cancelling common arms and the common child recovers any comparison of $W$'s. The [bounded-degree code](TreeThree/StarHighKit.lean) replays the entire old suffix after $y$ with at least as many moves, each with an arm missing $A$. No inserted term can enter a replay term. [MarkedCut.low](TreeThree/MarkedLow.lean) checks the cost including the copies needed to maintain unit growth. This would strictly lengthen the play.
2. **A costly marked survivor would buy time.** Suppose a fully marked available triple costs more than $s$. Retain a copy of $E$ or $Y$ in each arm. Those three copies cost $t+1$ altogether. [Interpolate](TreeThree/MarkedTrim.lean) between them and the survivor at every cost from $s$ down to $t+1$. These $s-t$ terms avoid every earlier constraint by transitivity. All are fully marked. The allowance is now $2s-t$.
3. **Use the time to replace $y$ and pay for the suffix.** Orient $y$ as $(C,V,L)$ where $C$ is unmarked and $V$ misses $E$. Otherwise the two other arms taking $E$ would admit $AEE$. Play $(U(C),Y,[Y,W])$ with the same one-colour construction. The fixed part costs at most $s+4$ because $|V|,|L|\ge m$. These terms are unmarked and avoid $AEE$. For the old suffix after $y$, reuse the [four cases of the second-move proof](Elongated.md). [MarkedCut.price, imageLate and avoid](TreeThree/MarkedQuiet.lean) bound the added cost by $3s$ per term, keep each image in the remainder and exclude each inserted triple from it. The charge is additive, so it suffices to reach $s+1+3s$ before replay starts. [MarkedCut.affordable](TreeThree/MarkedOffer.lean) gets a strict gain even with an empty old suffix.

For the separation in step 3, one image has an arm missing $A$. A second has only one slot able to receive $Y$. In the other two, the two arms receiving $Y$ in the inserted term force $U(C)$ into the remaining slot. That slot either misses $C$ or is $C$ itself. Both are impossible.

Move all subsequent fully marked terms forward in their old order. They are affordable by the argument above, and no fully marked term enters an unmarked term. If even one moved, there is now room **before** $y$ for a one-vertex extension of $y$. [Adding a unary parent](TreeThree/MarkedBase.lean) on its unmarked arm preserves the required exclusions. Keep $y$ too. The extension cannot enter any later move since $y$ could then enter it. The gain contradicts optimality.

Finally, replacing either part by a longer play could only make any retained later moves easier to afford. This proves separate optimality. [TrioCutOpt.cut](TreeThree/TrioCutOpt.lean) formalizes the argument from affordability and [MarkedCut.split](TreeThree/MarkedSplit.lean) applies it after the first move.

## What is left

The equation eliminates all choices about how to mix the two games. Neither $M$ nor $N$ has been evaluated. The [next two divisions](MiddlePairs.md) now isolate a game with only one varying tree. [An independent approach](Rays.md) counts long final segments from the live shapes at a given prefix. The counting extension still needs formal verification. Neither route changes the global bounds. See the [source and proof review](PRIOR_ART.md#the-cut-at-the-first-unmarked-triple).
