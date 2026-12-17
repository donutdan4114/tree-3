# Evaluating the remaining comb game

**Status.** [Optimum.exactComb](TreeThree/Optimum.lean) verifies the formula below in Lean for every starting turn at least 4096. It continues [FourFork.md](FourFork.md). The two earlier maxima in [Barstein's preprint, §8](https://hexagonmath.org/pdf/2612.03285v1#page=18) still determine the unknown input. The paper proofs give intuition. The Lean files provide the precise statements and all dependencies.

## Formula

Fix $u\ge4096$ and let $f=\lfloor (u-1)/2\rfloor$. For the game of combs with at least $r$ forks from turn $u$, write $v_r=u+P(u,C_{\ge r})$. Then

$$
v_f=
\begin{cases}
u+1 & u=2f+1,\\
2f+1+A(f+2,0) & u=2f+2,
\end{cases}
$$

and

$$
\boxed{v_r=2r+1+A(r+2,v_{r+1}-2r-2)\qquad (3\le r<f).}
$$

Thus, given $u$, one can express Barstein's height $h(3)=v_3$ using only the ordinary two-argument Ackermann function and descending recursion. There is no further optimization over combs. The value of $u$ remains unknown.

The value of $v_f$ follows from the initial budget. In the odd case the first tree must consist of $f$ forks and no unary steps, so no further term in this class is possible. In the even case any opening tree has $f$ forks and at most one unary step, so it embeds in every comb of at least $f+1$ forks. Thus the game is confined to exactly $f$ forks. Its $f+1$ run coordinates have initial budget 1, giving the claimed answer by [FourFork, §1](FourFork.md#1-budgets-on-tuples).

It remains to establish the recurrence at $p=f-1$. The smaller indices follow from [FourFork, equation (1)](FourFork.md). Put $c=2p+1$ for the overhead of the exactly-$p$-fork layer.

## Even $u$

Here $u=2p+4$. We can repeat the argument of [FourFork, §§3–4](FourFork.md#3-the-first-play-with-exactly-r-forks-is-late) with $r=p$ after replacing its lower bound for the first cut. The only use of $r\le f-2$ beyond $r\le u$ and the ability to play the layer was to guarantee $d=u-(2r+3)\ge2$ in that bound.

Specifically, let $j$ be the first turn with exactly $p$ forks in a longest play. If $j\le 2^{u^2}$, the same argument up to the first upper bound there gives

$$
T+1\le F_p^{2Q+1}(4),\qquad Q=(j+3)^u\le 2^{u(u^2+1)}
$$

for the final next turn $T$. But by the formula for $v_f$ the higher layer alone reaches

$$
v_f=2p+F_{p+1}(4).
$$

We can now play the entire exactly-$p$-fork layer with initial budget $v_f-c=F_{p+1}(4)-1$. By [FourFork, equation (2)](FourFork.md) the resulting endpoint is

$$
c-3+F_p^{F_{p+1}(4)-1}(4).
$$

As $p+1\ge\lfloor u/4\rfloor$, we have $F_{p+1}(4)\ge b_{\lfloor u/4\rfloor}>2Q+3$, contradicting maximality. Hence $j>2^{u^2}$. Section 4 of that note applies unchanged, so all higher fork counts can be played first. This proves the recurrence at $p$.

## Odd $u$

Here $u=c+2$. Beginning with the pure $f$-fork comb leaves all exactly-$p$-fork combs available and excludes every higher fork count. They have initial budget 3 at $u+1$. The attainable endpoint is therefore

$$
E=c-3+F_p^3(4). \tag{1}
$$

We will show that opening with $p$ forks always falls short of $E$. We may extend such an opening to have exactly two unary steps. This replaces the first term by one into which it embeds, so every allowed continuation remains allowed by transitivity. It suffices to bound the longest continuation of the extended opening, even if it allows more choices than the original. No later term can have $p+2$ or more forks, since the extended opening has just $p+2$ steps on its main path.

### Surviving runs

Write the two unary positions of the extended opening as $i\le l$ in the run list indexed from 0 to $p$. Denote a later exactly-$p$-fork term by $x$ and an exactly-$(p+1)$-fork term by $y$.

* If $i=l$, a surviving $x$ has $x_i=0$ or $1$. A surviving $y$ must have $y_i=y_{i+1}=0$.
* If $i<l$, a surviving $x$ has $x_i=0$ or $x_l=0$. A surviving $y$ must have $y_i=y_{l+1}=0$.

For the assertions about $y$, ignore the extra leaf at fork $k$ (numbered from 0), turning that fork into a unary step. This merges $y_k,y_{k+1}$ into $y_k+1+y_{k+1}$ and leaves the other runs in order. The resulting $p$-fork comb embeds in $y$. In the repeated-position case choose $k=i$ to see why both entries must vanish. In the distinct-position case choose $k=i$ to force $y_{l+1}=0$ and $k=l$ to force $y_i=0$.

Thus the higher terms are a single class of $p$ free coordinates after discarding two forced zeros. The lower terms can be partitioned into two classes of $p$ free coordinates by retaining the case of the first listed equality whenever both apply. Within any one of the classes, coordinatewise increase gives embedding.

The formalization proves the projection with the two forced zeros in [Survivor.project](TreeThree/Survivor.lean). [Merge.enter](TreeThree/Merge.lean) proves that merging two adjacent runs suffices for a tree embedding.

### Bounding the ending

Consider a longest play with this opening. It must contain a later exactly-$p$-fork term since the pure $p$-fork comb could otherwise be appended. Let $j$ be the turn of the first such term and call it $x$. From turn $u+1$ to turn $j-1$ there are only higher terms. Their overhead is $c+2$, and the first budget for their $p$ free coordinates is 1. Hence

$$
j\le c+2+A(p+1,0)=c-1+F_p(3). \tag{2}
$$

In the suffix after $x$ there is at most **one** unrestricted class of $p$-tuples, namely the other class of lower terms. We justify the count of all remaining classes.

1. In the class containing $x$, every later term must have a deficient free coordinate relative to $x$. Record the first such position and its value and delete that coordinate. This gives at most $j$ classes of $(p-1)$-tuples.
2. Among higher terms, if $j>u+1$, the first higher term already occurred at $u+1$ and had coordinate sum at most one. Every later higher term is deficient relative to this first one in some free coordinate. This gives at most one class of $(p-1)$-tuples.
3. If $j=u+1$, use $x$ itself to restrict the higher terms. In the repeated-position case merge at $i$. The merged value is 1, which accommodates $x_i\le1$. In the distinct-position case with $x_i=0$ merge at $l$. The zero at position $i$ accommodates $x_i$, and the merged run is $y_l+1$. In the other case $x_l=0$ and we merge at $i$, leaving zero at position $l$ and merged value $1+y_{i+1}$. In every case, after omitting the automatically satisfied position, the other $p$ entries of the merged word are exactly the $p$ free coordinates of $y$ in order, with possibly one of them increased by 1. If those free coordinates dominate the corresponding entries of $x$, the earlier $x$ embeds in $y$. Thus a free coordinate must be deficient, giving at most $j$ classes of $(p-1)$-tuples.

The third argument works for every j. [OddChart.lean](TreeThree/OddChart.lean) uses that uniform version to avoid splitting by the time of the first lower term. [TwoTags.lean](TreeThree/TwoTags.lean) and [OddBudget.lean](TreeThree/OddBudget.lean) bound the resulting suffix.

The refinement of [FourFork, equation (3)](FourFork.md#4-comparing-two-endings) applies with $D=2j$, $m=p$, at most one full-dimensional class, and start turn $j+1$. It gives

$$
T+1\le F_p^2\big(32pj(j+2)\big).
$$

Put $M=F_p(3)=F_{p-1}(4)\ge b_{p-1}$. In particular $M\ge 2p+2$ and $M\ge64$. By (2), $j\le2M$, so

$$
32pj(j+2)\le192M^3<2^M\le F_{p-1}(M)=F_p(4).
$$

Strict increase gives $T+1<F_p^3(4)$, below (1). This proves optimality of the pure $f$-fork opening in the odd case and finishes the recurrence.

## Source check

The only external tuple bound used in these two notes is Proposition 2.3 in [León Sánchez and Ovchinnikov, p. 3](https://arxiv.org/pdf/1508.07508#page=3). The authors' [corrigendum, p. 1](https://arxiv.org/pdf/1710.07632#page=1), addresses inequality (3.5) and Lemma 3.12. It confirms that the other statements remain valid. The formal proof [GeneralLex.tupleEndpoint](TreeThree/Tuples.lean) derives both directions in Lean. The cited proposition supplies mathematical context.

## A verified arithmetic consequence

See [Agreement.lean](TreeThree/Agreement.lean) and [Hundred.lean](TreeThree/Hundred.lean) for the Lean proofs.

Write $N=v_4-8$. The final layer gives $h=7+A(5,N)$. The fourth Ackermann row has $A(4,n)+3=b_{n+2}$, as proved in TreeThree.Bound.ack_four. Since $N>0$, the fifth row then gives

$$
h-4=A(5,N)+3=b_{A(5,N-1)+2}.
$$

In particular the number of trailing decimal digits shared by TREE(3) and TREE(4) is itself a tower. The index in this expression is at least 21 because $v_4 \ge u \ge 4096$. Barstein's tower stabilization gives the last twenty digits for the height itself.

$$
h \equiv b_{21}+4 \equiv 98615075353432948740 \pmod {10^{20}}.
$$

The last twenty digits of the height are 98615075353432948740. The corresponding digits of TREE(3) are 94460301413731794943. The exact length of the common suffix of TREE(3) and TREE(4) is h − 4 and ends in 98615075353432948736.
