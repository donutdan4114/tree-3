# Postponing whole layers of combs

**Status.** [Optimum.exactComb](TreeThree/Optimum.lean) checks the resulting arithmetic formula in Lean, including the remaining cases from [TopLayers.md](TopLayers.md). This proof extends the approach in Geir Barstein's [*The Arithmetic Structure of Friedman's TREE Function*](https://hexagonmath.org/pdf/2612.03285v1), §§6–8. We have not established priority or obtained independent human review.

The exposition below gives the motivation. The Lean argument uses a sum budget for each tagged tuple, which suffices for all applications. This saves a factor of the dimension when counting the first deficient coordinate. The compression in [Funding.lean](TreeThree/Funding.lean) writes the identifying integer into every long position. [Cuts.lean](TreeThree/Cuts.lean) compares both affordable layers at once, so the even upper boundary follows from the same estimate. [Exchange.lean](TreeThree/Exchange.lean) assembles these proofs.

## Result

A one-colour comb has a main path. Each step is either unary or a fork with one extra leaf. Record its runs of unary steps as $(a_0,\ldots,a_r)$ for $r$ forks. Its size is $1+2r+\sum_i a_i$. Embeddings preserve meets and may move the root. They cannot decrease the number of forks. At equal fork count they are exactly coordinatewise comparison, since all forks must match in order and the longer final arm is available.

Write $C_{\ge r}$ for combs with at least $r$ forks. Write $P(t,S)$ for the longest sequence of members of $S$ beginning at turn $t$, with size at most the turn and no earlier term embedding in any later term. All endpoints in this note are the **next free turn**. Write $A$ for the Ackermann function with $A(0,x)=x+1$, $A(m+1,0)=A(m,1)$ and $A(m+1,x+1)=A(m,A(m+1,x))$.

Fix $u\ge4096$, and put

$$
f=\lfloor(u-1)/2\rfloor,\qquad v_r=u+P(u,C_{\ge r}).
$$

For every $3\le r\le f-2$, the following recurrence holds.

$$
\boxed{v_r=2r+1+A(r+2,v_{r+1}-2r-2).} \tag{1}
$$

In particular $v_3=7+A(5,v_4-8)$. The only comb maximum required to start the recurrence is $v_{f-1}$. Its entire game uses just the three fork counts $f-1,f,f+1$.

To see the last assertion, the first move has $p=f-1$ or $f$ forks and at most $u-1-2p$ unary steps. Its main path has at most $u-1-p\le f+2$ steps. In any comb with at least $f+2$ forks, assign these steps to successive forks, ignoring extra leaves at unary matches. The first move would embed. Thus all later moves have at most $f+1$ forks.

In the notation of [Barstein, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18), $u$ is the endpoint after the colour and noncomb stages. If those reductions and the terminal formula hold, then $h(3)=v_3$ and

$$
\operatorname{TREE}(3)=4b_{4+A(5,v_4-8)}-1,\qquad b_0=2,\quad b_{i+1}=2^{b_i}.
$$

This note alone leaves the colour endpoint $W$, the noncomb endpoint $u$ and the remaining comb endpoint $v_{f-1}$ to be evaluated. [TopLayers.md](TopLayers.md) gives a formula for the last of these in terms of $u$. No numerical value for the height follows here.

## 1. Budgets on tuples

For $m\ge 2$, $x\ge 3$, set $F_m(x)=A(m+1,x-3)+3$. Superscripts on these functions denote iteration. By the Ackermann recurrence,

$$
F_2(x)=2^x,\qquad F_m(x)=F_{m-1}^{\,x-2}(4)\quad(m\ge3).
$$

These functions are strictly increasing and $F_m(x)\ge2^x$ on this domain. For the last inequality, when $m>2$ the first iteration at 4 gives at least 16 and each additional iteration at least doubles the current value. Also $F_m(4)\ge b_m$, by induction from $F_2(4)=16$ and $F_{m+1}(4)=F_m(F_m(4))$.

For a bad sequence in $\mathbb N^m$ under coordinatewise comparison, let the coordinate sum at step $i$ be at most $d+i$, starting with $i=0$. For $d\ge1$ the longest length is $A(m+1,d-1)-d$. For the upper bound append the nonnegative slack as one more coordinate. Degrees are then exactly $d+i$ and badness is preserved. Apply the result of Moreno Socías given in [León Sánchez and Ovchinnikov, Proposition 2.3](https://arxiv.org/pdf/1508.07508#page=3) (see also their [corrigendum](https://arxiv.org/abs/1710.07632)).

For attainability let $B_m(d)$ be the next budget of the following construction. In one dimension descend from $d$ to zero, so $B_1(d)=2d+1$. For $m>1$ and $d=0$ play just the zero vector. For $d>0$ take the construction at $(m,d-1)$ and raise the first coordinate of every term by one. Then use zero in the first coordinate and run the $(m-1)$-dimensional construction starting at the resulting budget. There is no embedding from the first block into the second, and

$$
B_m(0)=1,\qquad B_m(d)=B_{m-1}(B_m(d-1)+1).
$$

Induction gives $B_m(d)=A(m+1,d-1)$ for $d\ge1$. For $d=1$ use $B_{m-1}(2)=A(m,1)$.

Consequently, if $m\ge3$ free coordinates have overhead $c$ and start at $t=c+d$, the optimal next turn is

$$
c+A(m+1,d-1)=c-3+F_{m-1}^{\,d}(4). \tag{2}
$$

## 2. An upper bound for interleaved tuples

Suppose a sequence beginning at turn $t\ge1$ is assigned to at most $D\ge1$ distinct classes of $m$-tuples, $m\ge2$. Within each class the sequence is bad and every coordinate is at most its turn. If $k$ classes occur and $T$ is the next turn, then

$$
T+1\le F_m^{\,k+1}\big(16mD(t+1)\big). \tag{3}
$$

To prove this, partition the sequence into intervals ending at each first visit to a class, plus a final interval, possibly empty. At the start $s$ of any interval, the earlier first visits have coordinates at most $s$. In any previously opened class, a later tuple has some coordinate smaller than at the first visit. Record the first such position and its value, and drop this coordinate. Thus before the possible new visit at the end, the interval uses at most $L=mDs$ classes of $(m-1)$-tuples. Within each such class badness remains.

Put $X=16mD(s+1)$ and let $s'$ be the next turn after the interval. We show $16mD(s'+1)\le F_m(X)$.

* For $m=2$, a class of integers first visited at $z$ contributes at most $z+1$ terms by strict descent. In order of first visit, each class at most doubles the running bound on the next turn plus one. Hence $s'+1\le (s+1)2^L+1$, allowing one new visit. Multiplication by $16mD$ gives at most $2X2^L\le 2^X$, using $L\le X/16$ and $X\ge64$.
* For $m\ge3$, apply (3) in dimension $m-1$ to the interval before its possible new visit. If its next turn is $z$ then
  $$
  z+1\le F_{m-1}^{\,L+1}\big(16(m-1)L(s+1)\big).
  $$
  Put $R=X/2$. The initial argument is at most $X^2\le 2^R\le F_{m-1}^{\,R}(4)$. Thus $z+1\le Y=F_{m-1}^{\,R+L+1}(4)$. Here $Y\ge X$, so $16mD(s'+1)\le Y(Y+1)\le 2^Y\le F_{m-1}(Y)$. Since $R+L+2\le X-2$, the required bound follows.

Iterating the interval bound proves (3). It also covers sequences of shorter tuples by appending zeroes in each class.

## 3. The first play with exactly $r$ forks is late

Fix $3\le r\le f-2$ and a longest play in $C_{\ge r}$ from $u$. Existence follows from the finite branching and well-quasi-order argument in [Barstein, Lemma 2.1](https://hexagonmath.org/pdf/2612.03285v1#page=3). An exactly-$r$-fork term must occur, since otherwise the smallest one could be appended. Let $j$ be its first turn and $Y$ that term.

All later terms have fewer than $u$ forks, because the initial term of size at most $u$ embeds in any comb with $u$ forks. They also have at most $r$ runs longer than $j$. Otherwise $r+1$ such runs and a separating fork between each pair would admit $Y$.

Record each run of length at most $j$ by its length plus two and each longer run by one. Pad to $u$ positions with zero. There are at most $Q=(j+3)^u$ labels. Within a label, keep the long run lengths as free coordinates and pad to dimension $r$. Coordinatewise increase implies embedding. Here $k\le Q$ since there is only one class per label. With $D=2Q$ the initial argument in (3) at turn $j+1$ is

$$
X_0=32rQ(j+2)\le 32Q^3\le 2^Q\le F_r^Q(4).
$$

Thus the final next turn $T$ satisfies $T+1\le F_r^{2Q+1}(4)$.

Suppose $j\le 2^{u^2}$. Then $Q\le2^{u(u^2+1)}$. Instead play only the layer with $r+1$ forks, whose overhead is $c=2r+3$ and whose dimension is $r+2$. Put $d=u-c\ge2$. By (2) its endpoint is

$$
c-3+F_{r+1}^{\,d}(4)=c-3+F_r^{\,Z-2}(4),
\qquad Z=F_{r+1}^{\,d-1}(4).
$$

We have $Z\ge b_{r+1}$ and $Z\ge b_{d-1}$. Since $2(r+1)+(d-1)=u-2$, the larger index is at least $\lfloor u/4\rfloor$. Now $b_i\ge2^{2^i}$ by induction, and $2^{\lfloor u/4\rfloor}>u(u^2+1)+3$ for $u\ge4096$ (check the first four values and advance by four). Hence $Z>2Q+3$, a contradiction to maximality. We have proved

$$
j>2^{u^2}. \tag{4}
$$

## 4. Comparing two endings

For terms after $Y$ with more than $r$ forks, let $k'$ count just the distinct labels actually used that have exactly $r$ long positions. Labels with fewer long positions need care in (3), since counting every such label as a full class would lose the estimate. We use the following refinement of (3).

**Refinement.** In addition to at most $D$ classes of $m$-tuples, allow up to $D$ classes of $(m-1)$-tuples. Count only the full-dimensional classes in $k$. The bound (3) still holds.

Indeed, split only at first visits to full-dimensional classes. The proof in §2 now takes $L=mDs+D$ in place of $mDs$. All inequalities there still hold, since $L\le X/16$, $16(m-1)L(s+1)\le X^2$ and $X\ge64$. The induction call can use the original (3).

For the terms with exactly $r$ forks, one of their $r+1$ coordinates must be smaller than the corresponding coordinate of $Y$. Record the first deficient position and its value, leaving $r$ free coordinates. This uses at most the coordinate sum of $Y$, hence at most $j$ classes. There are at most $Q$ smaller classes for the remaining terms with more than $r$ forks. Apply the refinement with $D=2Q$ and $a=\lfloor j/4\rfloor$. We have $X_0\le b_a\le F_r^a(4)$ since $\log_2 X_0\le 5+3j^2<2^a$ for $j\ge4096$. Consequently

$$
T+1\le F_r^{\,a+j+k'+1}(4). \tag{5}
$$

Let $g$ be the greatest number of moves using only terms with more than $r$ forks that can be played from turn $j$ after the fixed prefix strictly before $Y$. We claim $g\ge32k'$.

Choose a witness for each of the $k'$ labels. Divide each bounded run length by $8u$, leaving its quotient in place. Encode the remainders increased by one as digits, with digit $8u+1$ for a long position and zero for padding, in base $8u+2$ with $u$ places. Call the resulting integer $h$. Replace all long positions by $p=\lfloor j/(4u)\rfloor$, and in the first of those positions use $p+32h+i$ for each $0\le i<32$. By (4) and $8u+2\le2^{u/2}$,

$$
32h+i<32(8u+2)^u<j/16.
$$

These substitutions only shorten runs. The new size is at most $2u+j/8+j/4+j/16\le j$. The positions with length at least $p$ are precisely the originally long positions because $j/(8u)<p$. From the first such position recover $h,i$, hence the original label. This produces $32k'$ distinct terms which all embed in their witnesses, so none is excluded by the fixed prefix. Playing them by decreasing size is legal, since an equal-size embedding between combs is an isomorphism. This proves the claim.

Suppose now a later term with more than $r$ forks exceeds size $j$. Its fork count $q$ is less than $u$. Shortening its runs gives terms at all sizes from $j$ down to $2q+1$, available after the prefix. Hence $g\ge j-2u$. Therefore

$$
g-k'\ge 31g/32\ge 31(j-2u)/32>a+2r+2,
$$

using (4) and $r\le u$. After the prefix and an attaining $g$-term continuation, no earlier term can enter the exactly-$r$-fork layer. By (2) we can finish with that layer alone at next turn

$$
2r-2+F_r^{\,j+g-2r-1}(4).
$$

This exceeds (5), a contradiction. All later terms with more than $r$ forks must therefore have size at most $j$.

Move all of them just before $Y$, keeping their order and preserving the order of the exactly-$r$-fork terms. They fit from $j$ onward, the smaller layer only moves later, and the higher layer never embeds into the smaller. Thus the first block has at most $P(u,C_{\ge r+1})$ terms. The lower block could start as late as $v_{r+1}$ without losing any of its terms. Conversely we can concatenate an optimal higher block and an optimal exactly-$r$-fork block. Evaluating the latter by (2) gives (1).
