# Triples that every optimum must use

**Lean proof for uncapped Three.** Every longest play must contain every eligible triple of binary trees through the next three allowances and far beyond. None can be played near the beginning. A binary tree here has at most two children at each vertex. All arms have at least three vertices. Match unordered arms bijectively, allowing injective meet-preserving embeddings with moving roots. Count shapes up to mutual embedding.

In the first unresolved block of TREE(3), total arm size at index $i$ starting from zero may reach $t+i$ with $t=844424930131967$. Put $T(0)=1$, $T(n+1)=2^{T(n)}$. Every eligible all-binary triple of cost strictly below

$$T(844424930131937)$$

occurs in **every** optimum of that block. In particular, all-path triples in this range are compulsory, yet impossible as the opening. The result selects part of the layer used in [opening recovery](Second.md). It leaves the first triple and both residual maxima unknown.

[BinaryDelay.atStart, actual and nextThree](TreeThree/BinaryDelay.lean) · [Replay lemma](TreeThree/ArmReplay.lean) · [Prior work](PRIOR_ART.md#compulsory-triples)

## A stronger threshold

For $t\ge42$ put $M$ equal to the first two grouped lengths in [TrioMore.length](TreeThree/TrioMoreNatural.lean) for the unrestricted triple game at $t-15$. Its full length is

$$L=M+w(t+M-18),\qquad H=T(t+M-30),$$

where $w(n)$ starts a one-colour game at $n+1$. Some terms in this larger threshold are unknown. We can discard $M$ to obtain the explicit subrange above.

Suppose an all-binary move $X$ occurs at index $i$ with $t+i+2\le H$. Combine its arms as $P=F_{X_1}(F_{X_2}(X_3))$, where $F_A(B)$ adds one root on $A,B$. This binary tree has at most $H$ vertices. Each later triple has some arm $V$ avoiding $P$. Otherwise all arms could take any arm of $X$.

By [Barstein's binary compiler](src/BinaryNative.lean) there is one map $c$ on these avoiders giving binary outputs of sizes between 3 and $C|V|$, where $C=(H+2)^{8H}$. A match of outputs implies a match of inputs. This direction is essential for preserving bad sequences.

## Why discarding the prefix helps

First take an unrestricted play of length $L$ at $t-15$. Replace every arm $U$ by $F_A(U)$ where $A$ is the three-leaf star. This costs exactly 15 vertices per triple. [Fork cancellation](TreeThree/GuardPair.lean) reflects any comparison to the given play. Every new arm contains $A$.

After this play, replace each original move following $X$ by $C$ consecutive moves. Use $c(V)$ on the chosen arm and $F_A$ on the two others, with $j$ unary parents above each fork, for $j=C-1,\ldots,0$. No earlier triple from the length-$L$ play can enter one of these moves because its three arms would need distinct targets and the binary code misses $A$. Sizes decrease within each group. Between groups, both forks must take fork positions. The branching roots must pass through any unary padding. Cancellation and reflection of the binary codes give an impossible comparison in the original suffix.

For the budget, [BinaryFunding.supplyPays](src/BinaryFunding.lean) bounds $C(H+2)$ by twelve exponentiations starting at $H$. This equals $T(t+M-18)$, at most $L$ by [BandTail.weakTower](TreeThree/BandTail.lean). The first copy needs at most $C(t+i+1)+2C+10\le t+L$. Each group earns the next $C$ units. Since $L>i+1$, this play is strictly longer, a contradiction.

## From delay to membership

Take the first $H-1-t$ moves. There are enough since the preliminary play alone reaches $L\ge H+2$. Every move in the prefix has a vertex with at least three children. It misses every all-binary target. Each such target costing at most $H-1$ remains eligible when the next allowance reaches that value. [Insertion](TreeThree/Insertion.lean) in an optimal suffix forces all of them to occur. This step would fail if the allowance were frozen earlier.

[One binary arm](OneArm.md) and the [actual large degree threshold](Balance.md) are also verified. The [linear marker alternative](DegreeDelay.md) remains a draft.
