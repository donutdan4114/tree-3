# A strict improvement over the five-iteration bound for TREE(3)

**Lean-verified result.** Take $w(x)$ to be the longest bad sequence of unlabelled rooted trees in which move $i$ has at most $x+i$ vertices, starting with $i=1$. Embeddings preserve binary meets, are injective and allow root movement. This is the weak tree function in [Goucher’s 2012 definition](https://cp4space.hatsya.com/2012/12/19/fast-growing-2/) and [Giroux, Definitions 3–4](https://arxiv.org/pdf/2601.19658#page=2). It differs from uppercase TREE.

Write $g^{[j]}(x)$ for applying $g$ exactly $j$ times to $x$. Let $f(m)=w^{[m]}(7)$. [Goucher, Theorem 1](https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/) gives the lower bound $f^{[5]}(8)$. [Goucher.comparison](TreeThree/Goucher.lean) verifies

$$
\boxed{ f^{[5]}(8) < f^{[\,f(f(8))+1\,]}(8) < \mathrm{TREE}(3). }
$$

This compares two mathematical expressions in the stated convention. It does not establish a world record, a first proof, or the absence of stronger estimates elsewhere. No numerical comparison with the separate arithmetic construction in [LowerDesign.md](LowerDesign.md) is needed.

The [three-page research note](paper/markers.pdf) gives the stronger version below. The first construction explains what is reused.

## The trees

Use the first colour only for the singleton at turn 1. Let 0 be blue and 1 green. A string is a chain read from the root. Parentheses list distinct child branches. Turns 2 through 8 are

$$
00,\quad 0(1,1),\quad 0(1(1,1)),\quad
01111,\quad 0111,\quad 011,\quad 1110 .
$$

For a one-colour tree $X$ write $P(a,b,X)$ for a green root with $a$ branches of the form $01$, $b$ branches of the form $0$, and a single additional branch carrying $X$ coloured green. Assume $a+b>0$. Let $Q(a,b,X)$ add one green parent above the root of $P$. The construction first uses only $Q$ and then only $P$. The extra parent is what makes two successive uses of the branch counts possible.

In these trees blue vertices are incomparable. Each has at most one descendant, and depth at most two. Thus the seven fixed terms are excluded. The proof of their legality and exclusion is in [GoucherPre](TreeThree/GoucherPre.lean).

Every embedding between trees of the same type has to match the roots and the parents of blue vertices, since blue depth is constant. From $P(a,b,X)$ into $P(c,d,Y)$, or between corresponding $Q$ trees, this implies

$$
a\le c,\qquad a+b\le c+d.
$$

At equality in both tests all target marker branches are occupied, so $X$ embeds into $Y$. No $Q$ enters any $P$ because the blue depth would decrease. See [GoucherReflect](TreeThree/GoucherReflect.lean). The [vertex counts](TreeThree/GoucherSize.lean) are $e+2a+b+|X|$ with $e=1$ for $P$ and $e=2$ for $Q$.

## How to spend the turns

At fixed $a,b$ use an entire optimal history for $w(x)$ as payloads. This fits from turn $e+2a+b+x+1$ onward. The following four $Q$ blocks begin at turn 9.

| $a$ | $b$ | $x$ | Earliest guaranteed start | Minimum length |
|---:|---:|---:|---:|---:|
| 3 | 0 | 0 | 9 | 1 |
| 2 | 3 | 0 | 10 | 1 |
| 2 | 2 | 2 | 11 | 3 |
| 2 | 1 | 6 | 14 | 7 |

The minimum lengths follow from descending paths, which show $w(x)\ge x+1$. The next turn is at least 21. In the first transition $a$ decreases. In the next two transitions $a+b$ decreases with $a$ fixed. These inequalities exclude all forward comparisons.

For fixed $a$ use $b=m,m-1,\ldots,1$. Start with $x=7$ and update $x$ to $w(x)$ after each block. The old block contributes $w(x)$ turns and reducing $b$ saves one vertex. The new block fits. This gives at least $f(m)$ terms from turn $e+2a+m+8$ for $m>0$.

Still using $Q$, take $a=1,m=8$, then $a=0,m=f(8)+1$. These passes fit because the first needs turn 20 and adds at least $f(8)$ moves, while the second needs only $11+f(8)$. Put $r=f(f(8))$. The second pass adds at least $w(r)\ge 2r$ moves. The last inequality holds at every $r\ge 11$ by the descending comb construction, and $r\ge 11$ follows already from $w(x)\ge x+1$. See [GoucherStart.build](TreeThree/GoucherStart.lean).

Switch to $P$. The available turn is at least $21+2r$, enough to start at $a=r,m=8$. Each pass adds at least $f(m)$ moves. Decrease $a$ by one and replace $m$ by $f(m)$. The two saved vertices and the turns just gained cover the new cost. The last pass uses $a=0$, so there are $r+1$ passes. [GoucherRuns.outer](TreeThree/GoucherRuns.lean) shows that their combined length is at least $f^{[r+1]}(8)$.

All these moves contain blue. In fact [Goucher.colour](TreeThree/Goucher.lean) proves that the next turn in the first colour stage alone is at least $21+f^{[r+1]}(8)$. Since $f(m)>m$, the improvement over five applications is strict.

## Using the remaining budget

The four initial $Q$ blocks already reach turn 21. The previous choice only required turn 20. Using even one more marker changes the input of the next iteration. Define

$$
R=f(f(9)+10),\qquad S=f^{[R+3]}(8).
$$

| Phase | Long branches $a$ | Initial short branches $m$ | Required turn | Guaranteed moves |
| --- | ---: | ---: | ---: | ---: |
| First $Q$ pass | $1$ | $9$ | $21$ | $f(9)$ |
| Second $Q$ pass | $0$ | $f(9)+11$ | $21+f(9)$ | $w(R)$ |
| All $P$ passes | $R+2$ down to $0$ | Start at $8$ | $21+2R$ | $S$ |
| All green | — | — | $21+S$ | $w(S+20)$ |

The second pass contributes at least $f(f(9)+11)=w(R)\ge 2R$. The next turn therefore permits $R+2$ long branches alongside eight short branches. Reducing the long count through zero gives $R+3$ passes. Since $f$ increases strictly, this improves the earlier $r+1$ bound.

Every move after the opening singleton has used blue. At least $S+20$ moves have been played. Starting now with only green vertices permits an entire weak-tree game at allowance $S+20$. The last step uses [FundingTail.protect](src/FundingTail.lean). Together [Goucher.comparison](TreeThree/Goucher.lean) and [Surplus.comparison](TreeThree/Surplus.lean) give

$$
f^{[5]}(8)<f^{[r+1]}(8)<S<S+20+w(S+20)\le\mathrm{TREE}(3).
$$

## What is still unknown

The number $w(x)$ itself involves a maximum, so this is a relative lower bound. The [repeated-marker bound](LowerDesign.md) instead uses explicitly specified arithmetic recursions. Neither lower bound is known to equal TREE(3).
