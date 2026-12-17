# An exchange by maximum degree

This paper argument extends the method in [Noncomb.md](Noncomb.md).
It has not been formalized in Lean or independently refereed. It uses the
three-parameter growth lemma of [Barstein, §6.1](https://hexagonmath.org/pdf/2612.03285v1#page=11)
and adapts the marker and list constructions of §§4 and 6.1.

For an unlabelled rooted tree let \(\Delta\) denote the largest number
of **children** of any vertex. As in Noncomb.md, write \(P(s,F)\) for
the longest bad play from budget \(s\) in a family \(F\). Put
\[
 A_d=\{T:\Delta(T)\ge d\},\qquad
 B_d=\{T:\Delta(T)=d\},\qquad
 E_0(n)=n,\quad E_{i+1}(n)=2^{E_i(n)}.
\]
An embedding preserves binary meets and can move the root. It carries
distinct children into distinct child branches, so \(\Delta\) is monotone.

## Claim

Suppose \(d\ge3\), \(s-d\ge2^{999}\), and \(s\le E_8(s-d)\). Then
\[
 \boxed{\quad s+P(s,A_d)= t+P(t,B_d),\qquad t=s+P(s,A_{d+1}).\quad}
\]
For example all \(3\le d\le\lfloor s/2\rfloor\) qualify if
\(s\ge2^{1000}\).

Iterating gives an exact reduction. Pick any \(D\ge3\) meeting the two
budget tests in place of \(d\). Begin with \(t_{D+1}=s+P(s,A_{D+1})\)
and set \(t_d=t_{d+1}+P(t_{d+1},B_d)\) for \(d=D,\ldots,3\). Then
\(t_3=s+P(s,A_3)\). Combined with the exchange in Noncomb.md this
expresses the noncomb endpoint by a high-degree remainder, successive
fixed-degree games, and the binary noncomb game. It does not evaluate
the fixed-degree games or the high-degree remainder.

## 1. A bounded-degree code

Fix an avoided pattern \(p\) with \(\Delta(p)\le d\) and
\(d+1\le |p|\le h\). There is a map \(\Phi_p\) on all trees avoiding
\(p\) such that

* each output has maximum degree exactly \(d\) and degree \(d\) at its root,
* \(|\Phi_p(X)|\le q|X|\) where \(q=(h+2)^{4h+6}\), and
* \(\Phi_p(X)\preceq\Phi_p(Y)\) implies \(X\preceq Y\).

The input degree is unrestricted. We prove the result simultaneously
for nonempty subpatterns \(b\) obtained by descending from \(p\), using
the same \(d,h\). A singleton \(b\) has no avoiders.

Let \(M_i\) be the complete \(d\)-ary tree of height \(i\) in edges.
The rank of a tree is the largest \(i\) for which \(M_i\) embeds. A
join of at most \(d\) children of ranks at most \(i\), at least one of
rank \(i\), has rank \(i\) unless all \(d\) children occur and have rank
\(i\). Indeed an \(M_{i+1}\) cannot enter any single child, so would
have to match at the new root. In particular a unary stem \(U^n\)
preserves rank.

At a state \(b\) with child patterns \(b_0,\ldots,b_{k-1}\), put
\(r=3|b|\), so \(1\le k\le d\). For a \(b\)-avoiding input \(X\), call
a root branch regular if it admits every \(b_i\) individually. There
are at most \(k-1\) regular branches, since \(k\) would permit an
assignment realizing \(b\) at the root. Each other branch misses some
\(b_i\). Assign it one such index and keep a fixed ordering of these
occurrences. All branches also avoid \(b\) itself.

Recursively code a regular branch in the same state \(b\), and an
assigned branch in state \(b_i\). This recursion terminates by input
size. To store an assigned payload \(Y\) of rank at most \(r-3\), use
\[
   I_i(Y)=[Y,U^i M_{r-2}, U^{2d-i} M_{r-2}].
\]
Here brackets form a new root on the listed arms. This item has rank
\(r-2\), including when \(d=3\), since the payload has smaller rank.
Form the header as a list of these items by replacing the empty list
by \(M_{r-1}\) and a head and tail by their binary join. Every header
has rank \(r-1\). For \(\Phi_b(X)\), join the header and the codes
of all regular branches, padding the regular positions with \(M_r\)
until there are \(d-1\) such positions. Every regular position has rank
\(r\), hence the result has rank \(r\) and size strictly exceeding
\(|M_r|\). These assertions follow inductively, since each \(b_i\)
has size at most \(|b|-1\).

For fixed \(b\), item comparison forces equal indices and comparison
of payloads. Descent into the payload fails by rank. Descent into a
marker arm fails by size, since the two source marker arms together
exceed the size of either target arm. At matching roots the marker
arms occupy both marker positions by rank. The longer source arm has
more than \(d\) stem vertices and cannot enter the shorter target arm,
which has fewer than \(d\). Comparing sizes in both positions gives
\(i\le j\) and \(2d-i\le2d-j\). The remaining matching compares the
payloads. Header comparison gives a subsequence assignment of items.
A nonempty source cannot enter a terminator by size or an item by rank.
A dive can only skip the first target item. At matching roots the
source tail is forced to the target tail by rank. This proves the
assignment inductively.

Finally an embedding between whole codes either descends into one
regular branch code, or matches the roots. Descent into a header is
excluded by rank and into padding by size. In a root match all \(d-1\)
regular positions go to the target regular positions by rank, and
actual codes cannot enter padding. The headers compare separately.
Induction on target input size recovers an embedding on every matched
input branch, using equal states at corresponding items. Regular and
assigned branches have disjoint target images. The recovered maps
therefore combine to give a meet-preserving embedding, proving reflection.

For the size estimate put \(M=(h+2)^{3h+1}\). Every marker used has
at most \(M\) vertices since \(|M_i|\le(d+1)^{i+1}\).
Charge each input vertex for its code root, padding and header terminator,
at most \(1+dM\). Charge each assigned edge for one list join, item root
and the two stemmed arms, at most \(2+2M+2d\). All payloads are then
accounted for exactly once. Since \(d\le h\), the total per input vertex
is bounded by \(q\).

## 2. What is left after the first term of degree d

Take an optimum in \(A_d\) and let \(p\) be its first term of degree
exactly \(d\), at turn \(h\). Such a term must occur, since otherwise
a star with \(d\) leaves could be appended. Call the earlier prefix
\(\pi\). Put \(n=h-d\). Then \(n\ge2^{999}\) and \(h\le E_8(n)\).
The second inequality holds at \(h=s\) and persists as \(h\) increases
since \(E_8\) increases by at least one per step.

The prefix must hit every family in \(A_{d+1}\) reflecting coordinate
order on \(1\le x\le y\le z\) and having size at most
\(d+2^{16}(1+x+y+z)\). Otherwise apply Barstein Lemma 6.1 with
budget \(n\) after subtracting \(d\) from each cost. The next actual
turn exceeds \(d+E_{12}(n)\). This exceeds \(q(h+2)\), since
\[
  (4h+7)\log_2(h+2)<2^h,\qquad
  q(h+2)<E_2(h)\le E_{10}(n).
\]
Here \(q(h+2)\) denotes the product of \(q\) and \(h+2\).
Now replay each subsequent \(p\)-avoider using its code with unary
stems \(q-1,\ldots,0\). The block for original turn \(h+1+i\) fits
from \(q(h+2+i)\). Blocks descend in size internally. Between blocks
the branching code root cannot enter a unary stem and §1 gives
reflection. All earlier moves have larger degree. This beats the optimum.

The saturation argument of Noncomb.md §2 now applies with two explicit
changes.

* Replace the protected star by one with \(d+1\) leaves. In the second
  family use a root with \(d\) leaves and the two-fork comb. All three
  families still reflect the parameters, each has size at most
  \(d+10+x+y+z\), and the unique vertex of degree \(d+1\) must match.
* For a three-vertex pattern \(Q\) use a root with \(x\) copies of \(Q\),
  \(y-x\) two-vertex arms and \(d+1+z-y\) leaves. Its degree is
  \(d+1+z\), its size \(d+2+x+y+z\). Matching these trees compares the
  counts of three-vertex arms, nonleaf arms and all arms.

Thus every available member of \(A_{d+1}\) has at most \(6h+4\)
branching vertices per path and fewer than \(2h\) child subtrees of
size at least three per vertex. Indeed the unchanged capping argument
uses at most \(h\) positions on each variable path, or at most \(h\)
arms of a fan, since all prefix terms have size at most \(h\).
Consequently the same record charts \(K,D\le E_4(h)\) and comb
codes \(L(T)\) are available.

## 3. The exchange

If a suffix term of degree greater than \(d\) has size above \(h\),
prune it down to a star of size \(d+2\). Playing the prunings of sizes
\(h,\ldots,d+2\) reaches \(2h-d-1\).
Use the family \([U^4p,C(x,y,z)]\) of Noncomb.md §4. The fresh
coordinate sum budget is
\[
     a=2h-d-1-(|p|+10)\ \ge\ n-11.
\]
The attaining triple play reaches at least \(b_{n-10}\), where
\(b_0=2\), \(b_{i+1}=2^{b_i}\). Since \(b_{n-24}\ge n\), this is
at least \(E_{14}(n)\). This covers the replay cost with strict room,
as
\[
     h+1+(2h+K+2D+4)<E_6(h)\le E_{14}(n).
\]

For suffix terms of degree exactly \(d\) use \(U^2[p,X]\); for those
of higher degree use \([[p,p],L(T)]\). All replacements and the
triple family have degree exactly \(d\). The marker tests of
Noncomb.md §3 apply unchanged, because \(p\) cannot enter a comb
and each degree-\(d\) payload avoids \(p\). These comparisons are
also the abstract lemmas in [BinCode.lean](TreeThree/BinCode.lean).
Replaying the entire suffix would strictly increase the endpoint.
Thus no such oversized term occurs. Move all higher-degree suffix
terms just before \(p\), and apply the same two-sided concatenation
argument as in Noncomb.md §4. This proves the claim.
