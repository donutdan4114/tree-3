# Why counting vertices with two nonleaf children is different

**Status.** This is a paper argument. It has not been checked in Lean.
It gives a counterexample to an exchange *after a prescribed legal prefix*.
Whether the exchange holds from the empty history remains open.

Use the binary noncomb stage and next-turn convention of
[Noncomb.md](Noncomb.md). All trees are binary, with a single colour.
Write $b(T)$ for the number of vertices having two nonleaf children.
Such a vertex must map to one of the same kind in any meet-preserving
embedding, since the two arms must occupy different child branches and
each must have at least two vertices. Thus $b$ is monotone. Write
$A=\{T:b(T)\ge 2\}$ and $B=\{T:b(T)=1\}$. A comb has $b=0$.

For every starting budget $s\ge 512$, there is a legal prefix $\pi$
consisting only of members of $A$ for which the following strict
inequality holds. Write $h=s+|\pi|$ for the next turn and $D$ for
the members of $A$ still available. All of $B$ is available. Then
$$
 h+P(h,D\cup B) > t+P(t,B),\qquad t=h+P(h,D).
$$
Here $P(h,F)$ is the maximum length starting at $h$ in $F$. Thus
even an optimal $D$ block followed by an optimal $B$ block loses in
this state. The prefix has size bounded independently of $s$.

## 1. Words and a residual family

An ordinary fork is any vertex with two children. A cherry is a fork
with two leaf children. Let $p$ be the seven-vertex tree consisting of
a root with two cherry children. It lies in $B$. A tree avoids $p$
exactly when its ordinary forks are pairwise comparable by ancestry.
Indeed two incomparable forks and their meet would give $p$.

Take $D$ to consist of the trees in $A$ with all three properties below.

* They avoid $p$.
* They have $b\le3$.
* At every fork, at least one child subtree has at most two vertices.

These conditions are downward closed within $A$. To obtain the desired
prefix, play all isomorphism classes of $A\setminus D$ of size at most
39, in order of nonincreasing size. At equal size a meet-preserving
injection is an isomorphism. No such tree can enter a member of $D$.

Conversely every member of $A\setminus D$ admits some prefix term.
If $b\ge4$, select four witnessing vertices, each with two children
and one grandchild through each child, at most 20 vertices in total.
Otherwise select the ten or fewer vertices witnessing $b\ge2$ and
also a violation of one of the other two conditions. For the latter
choose a copy of $p$ or a fork with a three-vertex connected subtree
in each child branch. These require only seven more vertices. Close
the selected set under meets and use the induced rooted tree. The
extra vertices have at least two children in the induced tree, whose
leaves were all selected. Hence at most 19 vertices were added. The
induced tree embeds, remains binary and has the required witnesses.
This proves the prefix assertion.

A **word** on $\{1,2\}$ has weight equal to the sum of its letters.
Order words by subsequence with $1\le2$. Each letter is a step of a
comb spine. A 1 is unary and a 2 has an extra leaf. An endpoint leaf
completes the comb. A subsequence comparison suffices to embed the
corresponding combs, and for combs it is necessary, since nonleaf
vertices must map to nonleaf vertices and forks must map to forks.
At fixed number $q$ of letters 2 this order is coordinatewise order
on the $q+1$ runs of letters 1, with fixed weight overhead $2q$.

Each member of $B$ is represented by three words. They describe the
stem above its unique counted vertex and the two nonleaf comb arms
below it, listed in any fixed order. The sum of the weights is at most
the tree size. Componentwise comparison suffices for embedding.

Each member of $D$ is represented by four words. Follow the path of
ordinary forks, always continuing into the arm with further forks,
or into the longer arm when neither has further forks. A discarded
arm is a leaf or a chain of two vertices. In the first situation
this follows because the continuing arm has size at least three.
Write an ordinary step as 1 or 2 as before, and use a separator for
a step whose discarded arm has size two. These separators are exactly
the $b$ counted vertices. The result consists of $b+1$ words. The
last is nonempty because the continuing arm at the last separator is
nonleaf. For $b=2$ append a fourth empty word. Weight is again at
most size. Componentwise comparison implies embedding. In detail,
three separators cannot compare into two because the source fourth
word would have to enter the empty word. Otherwise match the first
$b$ separators in order, use the indicated word comparisons between
them, and finish the source path at or before any unused separator.
If a word ends immediately before a matched separator, its last step
may skip intervening target vertices on the way to that separator.

Conversely $D$ contains a family representing **four unrestricted
words** $w_1,w_2,w_3,w_4$. Write them in order with three separators
and append a single 1 after the last word before the endpoint leaf.
The size is
$$
             11+\sum_{i=1}^4 |w_i|_{\rm wt}.
$$
Here each separator costs three and the final unary step and leaf
cost two. Embedding implies componentwise word comparison. The three
counted vertices must be matched in order. Between matched vertices
all nonleaf steps lie on the target path. After the last separator
the continuing source arm can hit the two-vertex side arm only if
$w_4$ is empty. In the other case comparison of the last comb arms
gives $w_4 1\le v_4 1$, implying $w_4\le v_4$ by removing the final
matched letter.

## 2. An obstruction to a uniform replay

Already the $p$-avoiders in $D$ have no map to $B$ reflecting
embeddings, even without a size constraint. Here is a direct
bad-sequence rank argument.

A class consisting of $j$ words and $r$ natural numbers is ordered
componentwise. Give it ordinal weight $\omega^{\omega j+r}$.
After its first term, every later term of a bad sequence is deficient in
some slot. A deficient number is smaller than the number in the first
term. Record the slot and value, then delete the slot. A deficient
word has fewer letters 2 than the length of the corresponding first
word, since that many letters 2 would accommodate the whole first
word. Record the slot and number $q$ of letters 2, and replace that
word with $q+1$ natural run lengths. For each tag, comparisons of
the remaining data imply original comparisons. Thus visiting one
class replaces it by finitely many classes of strictly smaller weight.

For a finite union with tags, sum these weights in nonincreasing
order, counting multiplicities. This ordinal strictly decreases on
each visit by the preceding replacement rule. By induction, it bounds
the rank of the tree of finite bad sequences, with rank at a node
given by $\sup_{u\text{ child}}(\operatorname{rank}(u)+1)$, with
zero at leaves. Hence the rank for $B$ is
at most $\omega^{\omega\cdot3}$ by the three-word description.

Order individual words first by the number of letters 2 and then
lexicographically on their run lengths. This is a linear extension
of the word order of type $\sum_{q<\omega}\omega^{q+1}=\omega^\omega$.
Lexicographically ordering four words gives order type
$\omega^{\omega\cdot4}$. Finite strictly decreasing sequences in
this well-order are bad, and their tree has rank equal to that order
type by induction on the last element. The four-word family in $D$
therefore has rank at least $\omega^{\omega\cdot4}$. A reflecting map
would send each finite bad sequence to a bad sequence, preserving
one-step extensions and hence not decreasing rank, which is impossible.
The same argument also excludes any coding into finitely many tags
of fixed-dimensional natural tuples. Allowing $k$ separators in
the construction gives $k+1$ arbitrary slots among general
$p$-avoiders.

## 3. Quantitative bounds for word products

The following clocks permit a numerical comparison for the prescribed
prefix. All superscripts on the clocks denote iteration. Use integers
$x\ge 64$ and put
$$
 H_{0,0}(x)=x+1,\qquad H_{j,r+1}(x)=H_{j,r}^{\,x}(x),\qquad
 H_{j+1,0}(x)=H_{j,x}(x).
$$
These clocks strictly increase in $x$, dominate $x+1$ and are
nondecreasing in $r$ at fixed $j$, by induction on $(j,r)$.
In particular $H_{0,1}(x)=2x$, $H_{0,2}(x)=x2^x$, and every
$H_{j,r}$ with $j\ge1$ dominates $2^x$.

**Lower bound.** A product of $j$ words and $r$ naturals, $j+r>0$,
with cost the total weight plus the sum of the numbers, attains
next turn at least $4H_{j,r}(x)$ from budget $4x$.

Induct lexicographically on $(j,r)$. For $(0,1)$ descend from $4x$
to zero. If $r>0$ and there is another slot, first set one natural
coordinate to $x$. In a second slot use the integers $3x$ down to
zero, realized by words of only 1s for a word slot. Set all other
slots to zero or empty. The next turn is $7x+1$. Now run the first
coordinate down from $x-1$ to zero. At each of these $x$ values use the
inductive construction on the other slots after subtracting the held
value from the available budget. Initially this leaves at least $4x$.
Each successive decrease of the held coordinate only improves the
remaining budget. Hence these blocks give the claimed iterate.

For $r=0,j>0$, initially use one word with $x$ letters 2 and a
first run descending from $2x$ to zero, everything else empty. This
gives next turn $6x+1$. Now fix $x-1$ letters 2 in that slot. There
are $x$ unrestricted runs, and after subtracting $2(x-1)$ the budget
is at least $4x$. Apply induction to the other $j-1$ words and the
$x$ runs. A comparison from the first block would require too many
letters 2. This proves the lower bound.

**Upper bound.** Suppose there are at most $D_0\le t$ tags from a
starting turn $t\ge64$. Each tag is a product of $j'$ words and $r'$
natural numbers, with $(j',r')\le(j,r)$ lexicographically, $j\le4$,
$r',r\le t$. Assume cost at most the current turn, and badness within
each tag. The next turn $T$ satisfies
$$
                   T\le H_{j,r}^{\,4D_0+4}(t^4). \tag{1}
$$

For $j=0$ use the tagged tuple estimate
[FourFork.md, §2](FourFork.md#2-an-upper-bound-for-interleaved-tuples).
Pad shorter tuples by zeros. In dimension zero each tag contributes
once at most. In dimension one first visits show
$T+1\le (t+1)2^{D_0}$, since each newly visited tag contributes at
most its first turn plus one terms in total. In dimension $r\ge2$
with $D_0\ge1$ that estimate gives
$T+1\le F_r^{D_0+1}(16rD_0(t+1))$. The initial argument is at most
$t^4$, and $F_r(x)\le H_{0,r}(x)$ for $x\ge64$. Indeed
$F_2(x)=2^x$ and $F_{r+1}(x)=F_r^{x-2}(4)$, so comparison follows
by iteration from the larger argument. The empty case is immediate.

For $j>0$ use induction on $(j,r)$. Split into intervals ending at
each first visit to a full tag of type $(j,r)$, plus a last interval
with no such visit. At the start $z\ge t$ of an interval, use the
deficiency rule of §2 on every earlier visited full tag. The first
visits had cost at most $z$. There are at most $z$ numerical
deficiencies per tag when counting slot and value together. The
word deficiencies require at most $4z$ tags per original tag.
There are at most $2z$ finite coordinates in each resulting tag.
With the old lower tags included, at most $D_0(1+5z)\le z^3$ tags
occur before the possible new full visit.

These tags have type at most $(j,r-1)$ if $r>0$, or $(j-1,2z)$
otherwise. Denote this pair by $(i,l)$. Increasing the starting
turn to $z^3$ for this subplay and applying induction gives next turn
at most
$$
 H_{i,l}^{\,4z^3+4}(z^{12})\le H_{j,r}(z^{32}).
$$
For $r>0$ the comparison follows from the successor rule. For $r=0$
use $2z+1\le z^{32}$ and first compare with $H_{j-1,2z+1}(z^{32})$.
To handle the input distortion use $z^{32}\le2^{2^z}$ for $z\ge64$,
so $z^{32}\le H_{j,r}^2(z)$. Thus the interval, including its
possible final visit, ends by $H_{j,r}^{4}(z)$. There are at most
$D_0+1$ intervals, proving (1).

## 4. Strict failure of the conditioned exchange

Any play consisting of a nonempty $D$ block followed by a $B$ block
starts with a four-word tuple of cost at most $h$. Apply the deficiency
rule of §2 to all subsequent $D$ terms. They need at most $4h$ tags,
each with three words and at most $h$ natural coordinates. The $B$
block needs one further tag of three words. Use (1) on this suffix,
enlarging the initial turn from $h+1$ to $h^3$. Its next turn is at most
$$
 H_{3,h}^{\,4h^3+4}(h^{12})
     \le H_{3,h+1}(h^{32})\le H_{4,0}(h^{32}). \tag{2}
$$
An empty $D$ block satisfies the same bound by applying (1) directly.
The family $D$ is downward closed within $A$, so every term in the
comparison is available after $\pi$.

Instead begin at $h$ with trees in $B$ consisting of $i$ unary
vertices above a fork, with one cherry arm and one cherry arm with
$j$ additional unary vertices above it. Each contains $p$ and hence
cannot enter any tree in $D$. The unique counted vertex must match,
so comparison requires coordinatewise increase in $i,j$. The cost
is $7+i+j$. The two-coordinate construction of
[FourFork.md, §1](FourFork.md#1-budgets-on-tuples) reaches next turn
$$
  7+A(3,h-8)=2^{h-5}+4.
$$
For $h\ge512$ this exceeds $11+4(h^{32}+1)$. The inequality holds
at 512, and $(1+1/h)^{32}<2$ thereafter, for instance by bounding
its binomial sum by the geometric series with ratio $32/h$.
Now use the four-word family of §1 with the lower bound of §3 at
$x=h^{32}+1$. After paying its fixed overhead of 11, the resulting
endpoint is at least $11+4H_{4,0}(h^{32}+1)$, strictly above (2).
This proves the claimed inequality.

The example rules out a proof that freely fixes the earlier upper
history and then exchanges the two classes in every residual game.
An exchange from the empty history could still depend on restrictions
specific to a globally optimal prefix. No such restriction is proved
here.

## 5. A sufficient restriction on an optimal prefix

There is a complementary replay result for a more restricted suffix.
It handles **every** first $B$ term, and makes precise one missing
hypothesis for using a marker argument. Let $E_0(x)=x$ and
$E_{i+1}(x)=2^{E_i(x)}$. Suppose a longest play in $A\cup B$, starting
at $s\ge512$, has first $B$ term $q$ at turn $h$. Assume its remaining
$A$ terms admit at most $E_3(h)$ tags, each with at most two ordered
words and at most $\lfloor h/16\rfloor$ natural coordinates. Assume
that total data cost is at most original size and within a tag
componentwise comparison implies embedding. Then **all remaining $A$
terms cost at most $h$**. In particular one can move them before $q$.

To prove the claim, represent $q$ by a stem word and two arm words.
Let $r$ count letters 2 in the stem, and $l\le m$ count them in the
arms, naming those arms $L,M$. Thus $2r+2l+2m\le h-3$. All later $B$
terms avoid $q$. If a word avoids a given word of length at most $h$
with $f$ letters 2, it has fewer than $h$ letters 2, and at most $f$
runs longer than $h$. Otherwise $f+1$ long runs and one separating
letter 2 between successive runs would suffice for an embedding.
Record the short runs literally and flag each long run, using at
most $(h+3)^h$ tags with end padding. Keep only the long run lengths
as free coordinates. At equal tag these suffice for reflection.

Set $R=r+2$ and $J=\max(l,\lfloor h/16\rfloor)+2$. Partition the
suffix into the following cases, assigning separate tags as needed.

1. The stem avoids the stem of $q$. Use the finite data for that
   word, with at most $r$ coordinates. Retain both arms unordered.
2. Some arm avoids $L$. Use at most $l$ coordinates for that arm
   and retain the original stem and the other arm as ordered words.
3. Neither of these cases applies. Both arms must avoid $M$, since
   either arm admitting $M$ would permit the other to receive $L$.
   Use finite data for both arms and keep the stem. An arbitrary
   ordering of the arms suffices for reflection.
4. An $A$ term has the assumed chart.

Use the first applicable case. Cases 2–4 can always be viewed as
two ordered words and a vector with at most $J-2$ coordinates.
For case 3 encode the two finite vectors by **one** comb word with
a fixed $2m$ letters 2, using its runs as coordinates padded by zeros.
Its additional cost is $4m$. Cases 2–4 together have at most $E_4(h)$
tags, since a pair of word tags needs at most $(h+3)^{2h}$ labels.

Within case 1 encode its vector by a stem with exactly $R$ letters
2. Use the first two runs for the tag $i$ and $K-1-i$, where
$K=E_4(h)$, and pad the remaining runs by zeros after the vector.
Prepend $J+1$ letters 2 to both arm words. In cases 2–4 encode the
vector and tag similarly in an arm with exactly $J$ letters 2.
Use the first ordered word as the stem with $R+1$ letters 2 prepended,
and the second as the other arm with $J+1$ letters 2 prepended.
All these are genuine $B$ trees. Between members of $B$ the unique
counted vertex must match, so embeddings compare the stem words and
compare the arm words up to permutation. The extra common prefixes of
letters 2 cancel in a word comparison, since the first prefix consumes
at least its own length of target positions. Case 1 cannot enter the
other cases by the arm counts, and they cannot enter case 1 by the stem
count. In cases 2–4 the larger arm count forces the intended assignment.
The two complementary tag runs force equality, so all comparisons
reflect. The overhead is at most $K+20h$, counting the fixed fork
letters, the optional $4m$ and the three fixed vertices.

If a later $A$ term costs more than $h$, prune it while retaining
an eight-vertex witness in $A$. Such a witness has a counted root,
one two-vertex arm and the five-vertex minimum $B$ tree as its other
arm. Any two comparable counted vertices suffice. For incomparable
ones, their meet is also counted and is above them. The pruning
argument of [Noncomb.md, §4](Noncomb.md#4-paying-the-overhead-and-exchanging)
therefore gives available $A$ terms of all sizes $h$ down to 8.
Play those instead of $q$ and the suffix, reaching turn $2h-7$.

Now play $B$ trees with exactly $R+1$ stem forks and $J+1$ forks
on each arm. Their fixed cost is
$$
 c=3+2(R+1)+4(J+1)\le 18+5h/4.
$$
They cannot enter any replay code. Vary three stem runs freely, with
all other runs zero. Comparison requires coordinatewise increase.
The budget $2h-7-c$ is at least $h/2$. The tuple construction of
[FourFork.md, §1](FourFork.md#1-budgets-on-tuples) reaches
$c-3+b_{2h-7-c+1}$ where $b_0=2$, $b_{i+1}=2^{b_i}$. This exceeds
$h+1+K+20h$, since $b_{\lfloor h/2\rfloor-5}\ge h$ for $h\ge512$
and the remaining iterations dominate $E_5(h)$. Replaying the whole
suffix would yield a strictly longer play. All terms before this
warmup were in $A$, so none can block the warmup or its replay.

This establishes the sufficient restriction. Section 4 shows why it
cannot be taken for granted for an arbitrary legal prefix.
