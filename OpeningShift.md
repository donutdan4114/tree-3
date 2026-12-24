# How much does one extra vertex change?

The two [seven-move openings](Seven.md) give two different continuation games. Start both with the usual allowance of eight vertices. Either one can beat **every** continuation of the other if we raise its allowance by one on every turn. Lean verifies a much larger separation than a single move. A finite check gives an obstruction to removing the extra vertex by a single substitution between different rows applied to each tree independently of the turn and history.

The [subsequent tie proof](Nine.md) resolves the comparison at the real allowance. The shifted estimates here also give the [improved upper bound](Ceiling.md).

This comparison starts **before** the [forced eighth move](Eight.md). Raising its budget to nine changes the game. Starting turn nine after actually playing the eighth tree imposes one more exclusion.

## Three starting allowances

Write $R_F(t)$ and $R_L(t)$ for the unrestricted maximum numbers of further moves after the corresponding row of the opening table. The first allowance is $t$, followed by $t+1,t+2,\ldots$. The same seven initial trees stay forbidden. There is no extra tree played when changing $t$. Let $H_F(t)$ and $H_L(t)$ be the corresponding maxima with blue required in every move.

Only $t=8$ gives the real game. For $N=\mathrm{TREE}(3)$,

$$
N=7+\max(R_F(8),R_L(8)).
$$

Let $T(n)$ be a power tower of $n+1$ twos and let $D(n)$ apply $T$ to $n$ successively $n$ times. For **either** row $i$, Lean proves

$$
7+2^{R_i(7)}\le N,\qquad 7+R_i(8)\le N,\qquad D(N)<R_i(9).
$$

So the extra vertex changes how far the game can go by an enormous amount. We cannot infer a small numerical gap between the two real continuations. [ShiftBounds](TreeThree/ShiftBounds.lean) proves all three inequalities and a stronger tower count in `jumpBinary`.

## What gets translated

In each opening let $z$ be the four-vertex pattern left unused on turn four, and $z'$ the corresponding pattern in the destination row. These can be the same. Let $B$ denote a blue leaf and $G$ a green root. Write $A$ for a forest of green-only children. A tree is marked when it contains $z$. A blue-containing tree that avoids both four-vertex patterns and the turn-two and turn-three trees is called clean here.

The [classification](TreeThree/ShiftClass.lean) gives the following possibilities in the blue-required game. The prohibition on turn six places each copy of the pattern immediately below a green root, unless it is the whole tree. The two blue leaves on turn seven allow at most one further blue-containing child. That child is clean or is a second copy of the pattern.

| Original tree | Tree in the other row | Added vertices |
|---|---|---|
| Clean $X$ | $G(X)$ | 1 |
| $z$ alone | $G(z')$ | 1 |
| $G(z,A)$ | $G(z',B,A)$ | 1 |
| $G(z,X,A)$ with a clean $X$ | $G(z',G(X),A)$ | 1 |
| $G(z,z,A)$ | $G(z',z',A)$ | 0 |

**Why this preserves legal play.** Any embedding between translated trees gives an embedding between the originals. For two marked roots, cancel one common copy of $z'$. In the remaining arms the distinguished blue-containing arm has to enter the only such arm on the other side. A bare blue leaf can use any of the three choices. A green parent over a clean $X$ cannot enter a blue leaf or the second tag, which has only green descendants. When both distinguished arms have a green parent the parents cancel. A second tag cannot enter a clean side. [ShiftOrder](TreeThree/ShiftOrder.lean) and [ShiftBonus](TreeThree/ShiftBonus.lean) check the possibilities.

An unmarked tree can precede a marked one. Its image $G(X)$ requires $X$ to enter a blue-containing arm. If the arm is a bare blue leaf, $X$ also fits in the tag. If that arm is the tag, [Shift.exchange](TreeThree/ShiftExchange.lean) shows the original tag also accepts $X$. If the arm is $G(Y)$, that tree already embeds in the old frame with side $Y$. The reverse comparison is impossible because the unmarked image avoids both tags. See [the cross comparisons](TreeThree/ShiftCross.lean) and [legality checks](TreeThree/ShiftGood.lean).

The earlier [three-vertex construction](TreeThree/ShiftReplay.lean) also works over complete histories and preserves the clean mixed sides as they are. The table describes the stronger [one-vertex version](TreeThree/ShiftOne.lean). Neither argument sorts the sequence.

## Four more moves and the final colour

Every translated tree contains a green ancestor of a blue vertex. These four trees have no such ancestor and can be appended in decreasing size.

$$
z',\quad BGG,\quad BG,\quad B
$$

Here consecutive letters denote a path. [ShiftTail](TreeThree/ShiftTail.lean) proves legality. [ShiftOne.extend](TreeThree/ShiftOne.lean) works for every blue-required sequence, optimal or otherwise. For either pair of rows $i,j$ and $t\ge3$ this gives

$$
H_i(t)+4\le H_j(t+1).
$$

For $t\ge4$ and $P(s)$ the maximum length of a one-colour game starting with allowance $s$, [ShiftPhase.phase](TreeThree/ShiftPhase.lean) proves the exact formula

$$
R_i(t)=H_i(t)+P(t+H_i(t)).
$$

The proof treats a pure move followed by an oversized blue-containing tree separately. It uses the forbidden blue edge already in the prefix, a pruning argument, and a one-colour replay. The early allowance is sufficient because an explicit blue-containing sequence brings the first unused turn to at least 128.

The new pure block starts at least five turns later. Three suffice to put the entire old pure game under a root with two extra leaves, producing nonbinary moves. The later game still has a binary block and a full comb ending available. This yields $2^{R_i(t)}\le R_j(t+1)$ and the stronger score comparison used above.

## A fixed substitution cannot do this at the real allowance

**Finite Python check.** Consider just the trees available on turn eight, up to isomorphism. For a tree $x$, let $d(x)$ count trees in this pool into which $x$ embeds, including itself.

| Pool | Opening | Trees | $d\ge16$ | $d\ge21$ |
|---|---|---:|---:|---:|
| Blue required | Fork first | 2,252 | 413 | 209 |
| Blue required | Path first | 2,252 | 416 | 207 |
| Unrestricted | Fork first | 2,452 | 478 | 251 |
| Unrestricted | Path first | 2,452 | 480 | 249 |

Suppose a fixed substitution preserves every legal one- and two-move continuation. It maps the first pool into the other. Whenever $x$ does not embed in $y$, the two moves $x,y$ are legal in this order. Thus their images must also be legal. Distinct shapes cannot embed in both directions, so the substitution is injective and hence bijective. Every comparison between images pulls back to one between the originals, giving $d(x)\ge d(f(x))$. At any threshold the source must have at least as many qualifying trees as the destination. The two thresholds contradict opposite directions in both games.

The [enumeration](tools/row_shift.py) constructs the sets of all embedded trees by taking child choices. A second matcher checks each forbidden test through size nine and all pairs through size six. Run `python3 -B tools/row_shift.py`. The counts have not been formalized in Lean.

This rules out the substitution even with free reassignment of sizes up to eight. A proof could still use earlier moves to choose the image, change the order of play, or restrict the argument to histories that attain the maximum.
