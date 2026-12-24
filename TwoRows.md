# Two possible second triples

**24 December 2026 UTC.** In every longest three-colour play the tree on turn **844,424,930,131,973** has three varying arms. Two are copies of the smaller star from the previous turn with a single leaf extended by one edge. The remaining arm is either another copy with a leaf extended or a star with a new leaf at its centre. See [TwoRows.uppercase and arms](TreeThree/TwoRows.lean) for the Lean statement in the same colour frame on both turns. A [subsequent exchange](Elongated.md) now proves the three elongated stars compulsory.

The three-arm game starts at $t=3m+2=844424930131967$, $m=2^{48}-1$, $d=m-1$. Cost is the sum of the three arm sizes and may be at most $t+i$ at zero-based index $i$. Every arm has at least three vertices. An earlier triple must never embed in a later triple. Match the arms by a permutation. Within each arm use a moving-root injective meet-preserving embedding with unordered siblings. A **blocker** of a triple is any move embedding into it. Set $K=2^{999t}$. The delay statements below exclude blockers throughout the first $K$ positions of every optimum. When a target is affordable at the cut, [insertion](TreeThree/PrefixReplay.lean) forces the target and every eligible predecessor in the suffix, up to mutual embedding.

Write $A,E,Z$ for stars on $m,m+1,m+2$ vertices. Let $U$ add a unary parent, $X=U(A)$ and $Y$ extend one leaf of $A$ by an edge. A bracket $[T_1,\ldots,T_n]$ adds a root above its arguments. Use $\ell$ for a leaf. An arm missing $A$ is low. One receiving $A$ but missing $E$ is middle. One receiving $E$ is upper.

## One question remains

[SixTests](TreeThree/SixTests.lean) assigned three bits to the [six candidates](CubeDelay.md#six-possibilities-for-turn-844424930131973). An answer of 1 means that no copy occurs anywhere in the block. [TwoRows.answers](TreeThree/TwoRows.lean) settles the first two bits and reduces the third to the exact choice.

| Second triple | $ZXY$ absent | $EXU(Y)$ absent | $ZY^2$ absent |
|---|---:|---:|---:|
| $Y^3$ | 0 | 0 | 0 |
| $EY^2$ | 0 | 0 | 1 |

The first two triples in the column headings **must occur**. The second one occurs after the first $K$ moves. The row $Y^3$ occurs on move two if and only if $ZY^2$ appears anywhere. The row $EY^2$ occurs on move two if and only if $ZY^2$ never appears. These statements apply to each longest play separately. This step alone leaves one question. [The next proof](TreeThree/JointSecond.lean) forces the answer 000. This changes neither global bound.

Two exchanges give the reduction. In both we suppose that a blocker occurs at index $p<K$ and replace the prefix through that blocker. Every subsequent triple avoids both the [forced first triple](StarOpening.md) $AE^2$ and the blocked target. In particular at most one arm can be upper if no arm is low.

## Packing three arms or two

[Slot.delayed](TreeThree/SlotReplay.lean) applies to every $ACF$ with $C$ middle and $F$ upper, provided **each** of $C,F$ costs at most $t+K$. This settles the case $F=Z$ left open by [the common upper code](SecondUpper.md). In particular it delays $AZX$ and $AZY$.

Here are the three images from [SlotTypes](TreeThree/SlotTypes.lean).

1. With a low arm $L$ and remaining arms $T,V$, use $(L,[E,T],[E,V])$.
2. Otherwise, if all three arms $T,V,W$ miss $F$, use $(X,X,[F,T,V,W])$.
3. Otherwise, the unique upper arm $W$ receives $F$. Both remaining arms $T,V$ miss $C$, since the other would receive $A$. Use $(A,[C,T,V],[E,W])$.

In a comparison between packed arms the marker $F$ or $C$ prevents descent into any variable subtree. The packed arm exceeds the marker in size, so the roots align. The marker must match its own copy. The remaining children compare in some permutation. A common fork child can also be cancelled. See [StarSpare.unpack](TreeThree/StarSpare.lean), [MixPair.reflect](TreeThree/MixPair.lean) and [SlotImage](TreeThree/SlotImage.lean).

Only the first type lacks an $A$ and only it has two upper arms. The others must match upper to upper. Their middle pairs are incomparable since $|A|<|X|<|[C,T,V]|$. All images miss [the preliminary play from the unary cube proof](CubeDelay.md). Its first row has two upper arms and every later row requires every slot to contain $E,Y$ or $D=[A,\ell,\ell]$. Neither $A$ nor $X$ meets that requirement.

A single copy per old move suffices. The increase in cost is at most $t+\max(|C|,|F|)$, uniformly over the suffix. The preliminary play has length $q\ge2^{1000t}$, so $p+1+2t+K\le q$ and $p+1<q$. The new play fits at every step and is strictly longer.

## No return of the minimum arm

[Slot.minimum](TreeThree/SlotMinimum.lean) delays every $ATV$ of cost at most $t+K$ avoiding $AE^2$. This includes arbitrary other arms. Orient $T$ to miss $E$. When $|T|\ge2$ take $C=[A,T]$ and $F=[E,V]$. Both markers individually fit and $ATV$ embeds into $ACF$. At the boundary $|T|=1$ the upper marker can cost one too much. In this case $ATV$ enters $AAV$, already covered by [the repeated-minimum delay](TreeThree/StarDelay.lean). This case is useful for the unrestricted statement even though a singleton is ineligible in Three.

In particular at every index $1\le p<K$ no arm can be mutually embeddable with $A$. Otherwise orient that arm first and replace it with $A$. The resulting triple has unchanged cost, avoids the first move and has just been blocked too early. [Slot.noMinimum](TreeThree/SlotMinimum.lean) checks this directly.

## One upper star and a unary arm

Put $Q=\mathrm{full}(d,3)$ and $R=\mathrm{full}(d,6)$, complete $d$-ary trees with heights in edges. [Extra.delayed](TreeThree/ExtraReplay.lean) protects $EXQ$. Both $X$ and $Y$ enter the complete tree of height two, so $EX^2,EXY$ enter $EXQ$. This removes the other two second rows. Moreover $U(Y)$ enters $Q$. The target is affordable by the cut, hence [Extra.question](TreeThree/ExtraDelay.lean) forces $EXU(Y)$ in the suffix.

### Four cases for the suffix

Set $J=[A,A]$, $H=[R,R]$. The [choice of images](TreeThree/ExtraImage.lean) is as follows.

1. Use the same low-arm case as in the first exchange.
2. With three middle arms use $(D,D,[E,T,V,W])$.
3. With one upper arm $W$ and an $X$-avoiding middle arm $T$, let the other middle arm be $V$. Use $(C(T),[H,V],[E,W])$, with $C$ the [binary spine](TreeThree/UnaryCubeSpine.lean) of the children of $T$, ending in $A$.
4. Otherwise there is one upper arm $W$ and both middle arms $T,V$ receive $X$. Neither receives $Q$, by the exclusion of $EXQ$. Apply [FullCode.compile](TreeThree/FullCode.lean) at height three to the two arms. Each output $c(T),c(V)$ misses both $E$ and $R$. Use $(J,[R,c(T),c(V)],[E,W])$.

Pad only the last slot with a string of unary parents. It has a branching root before padding. In each type the comparison between the corresponding guarded arms reflects after dropping source padding and passing through target padding.

As before the first type separates by the low arm and two upper arms. In cases 2–4 the upper arm must take the upper arm. In case 2 the two middle arms both equal $D$. In the last two cases the first arm misses $D$ and the second receives $R$, which cannot enter $D$. This excludes comparisons with case 2 either way and fixes both middle positions within cases 3 and 4.

Between the last two cases $J$ cannot enter $C(T)$ because every side of that spine misses $A$. The terminal is too small. In the reverse direction $H$ cannot enter the packed pair. The marker $R$ would need two slots, and only one is available. See [ExtraSplit](TreeThree/ExtraSplit.lean) and [MixPair.exclude](TreeThree/MixPair.lean). Within a case, [ExtraPair](TreeThree/ExtraPair.lean) and [ExtraReflect](TreeThree/ExtraReflect.lean) recover a matching of the old arms. The two encoded arms in case 4 may exchange places.

### Two changes to the preliminary play

Start with [the unary cube sequence](CubeDelay.md). At indices 7 and 8 replace $EDD,YDD$ by $EDU(D),YDU(D)$ respectively. Both now cost $t+6$ and retain the previous marks, so the mark proof of legality still works. Every row has at least two arms unable to enter $D$. For the modified rows they are $E$ or $Y$, and $U(D)$. This excludes entry into case 2. The first row misses the other images by upper count or low arm. Every later row needs $E,Y$ or $D$ on each arm. Neither $C(T)$ nor $J$ receives any of the three. See [ExtraWarm](TreeThree/ExtraWarm.lean).

For old cost $r$ the unpadded price is at most $br+b$ with $b=2^{600}$. The spine costs at most $m|T|$, the rank code at most $(d|R|+2)|T|$ per input, and the fixed costs including **both** copies of $R$ in $H$ fit the additive $b$. See [Extra.Image.price](TreeThree/ExtraReplay.lean). With $b$ copies per move and padding decreasing from $b-1$ to zero, the first group fits by
$$b(t+p+3)\le 2bK\le2^{1000t}.$$
The strict cost decrease prevents comparisons inside a group. Each group buys the next increase of $b$. [PrefixReplay](TreeThree/PrefixReplay.lean) now contradicts optimality.

An earlier paper version treated only $EX^2$. There case 4 is empty. Case 3 can use $[Y,V],[Z,W]$ in the last two slots. The extra star $Z$ misses the packed upper arm of case 2, while $C(T)$ still misses $D$. The verified version uses the larger target and the same upper guard in cases 3 and 4.

## What the remaining question controls

**Finite calculation and paper argument.** At cost exactly $t+2$, [the two surviving rows](AfterStars.md#counting-and-identifying-the-short-list) give 35 and 37 omissions. Let $G$ be $E$ with one leaf extended. The 30 omissions above the opening and $Y^2G$ are common to both rows. Let $\mathcal R$ consist of $U(Y)$ and three variants of $A$ with the same root degree. Their nonleaf children are respectively a three-vertex path, a three-vertex star, or two two-vertex paths. The other children are leaves. These four and $G$ are exactly the one-vertex extensions of $Y$. The extensions of $E$ are $Z,U(E),G$.

* After $Y^3$ the four further omissions are $Y^2T$ for $T\in\mathcal R$.
* After $EY^2$ the six further omissions are $EYT$ for $T\in\mathcal R$, $ZY^2$ and $U(E)Y^2$. The extension $EYG$ already receives $AE^2$.

Thus among the 253 triples of this cost with all three arms receiving $A$, 212 occur in either case and 31 are absent in either case. The remaining ten depend on the final question. This uses [the verified criterion](TreeThree/SecondShadow.lean) and [a finite enumeration](tools/short_list.py). The counts themselves have no Lean certificate.

## Why the last step does not repeat

Suppose the target were $EY^2$. When there is one upper arm, some middle arm $T$ misses $Y$. Simply leaving it unchanged in place of $C(T)$ is insufficient. For example $T=D$ is allowed. The preliminary row $EYD$ now enters $(D,[H,V],[E,W])$ because $Y$ enters $H$. So the replacement is illegal even before checking all comparisons between images. [The earlier obstruction](JointDelay.md#words-of-avoiders) also cautions against trying to remove the extra marker by a uniform code. [Using the third move as an additional constraint](Elongated.md) resolves the question while preserving this counterexample.

[Independent checks and search scope](PRIOR_ART.md#the-last-two-second-rows) · [An earlier dichotomy](JointDelay.md)
