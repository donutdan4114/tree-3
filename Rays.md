# Counting the suffix after about one eighth of a block

**Paper argument, 24 December 2026 UTC.** See [the paper audit](PRIOR_ART.md#counting-several-surviving-families). This is a proposed extension of [Counting](https://github.com/donutdan4114/tree-3/blob/ba9c5c3106faf3ed04aacfb18860bb86261170eb/Counting.md). The new cutoff, classification and counts below have no Lean certificate. They determine the best remaining length after a suitable prefix. They leave the prefix and the value of TREE(3) open.

## Statement

In Three, play unordered triples of unlabelled rooted trees of at least three vertices each. In Pair, replace one arm by a fixed singleton. Match the arms bijectively by moving-root, injective, meet-preserving embeddings. Siblings are unordered. In Pair the singleton must match the singleton, so ignore it when discussing the arms. Cost is the total number of vertices including the singleton. Earlier moves may never embed in later moves. Use the ordinary growing allowance, starting at $t$ with an increase of one per move. Write $b=9$ for Three and $b=7$ for Pair.

Consider a legal prefix of length $p$. Say a shape is live if it is eligible and no prefix move embeds into it. Work throughout up to isomorphism, equivalently mutual embedding. Let $s=t+p$ be the next allowance, $h=s-b$ the excess allowance, $C$ the number of live shapes of cost strictly below $s$, and $m$ the maximum length of a continuation. Call cost $s$ the full layer. The following test is local. For $h\ge20$, inspect the full layer.

1. If it is empty, $m=C$.
2. If it consists only of ordinary rays as defined below, use the group count in Section 2.
3. If it consists of exactly one ordinary ray and one associated ladder from Section 3, use the ladder count there.

The local answers apply even to poor prefixes. For the guarantee, assume the prefix belongs to **some globally longest play** of length $M$. Then $m=M-p$. The test must succeed whenever
$$
m<7h-40\,000\,000,
\qquad\text{equivalently}\qquad
M+7b+40\,000\,000<7t+8p .
$$
The hypothesis implies $h>20$. In the actual Three block the inequality reads
$$
M<8p+5\,910\,974\,470\,923\,706.
$$
The fixed subtraction is deliberately loose. The guarantee concerns every longest play, with no advance knowledge of $M$ required for applying the local test.

## 1. Rays, defects and pruning

Use $P_l$ for the path on $l$ vertices rooted at an end, $S_l$ for the star on $l$ vertices rooted at its centre, $U$ for adding one unary parent, and $[T,V]$ for a new root over two subtrees. The two minimum arm shapes are $P_3$ and $S_3$. Every arm can be pruned to at least one of them. A path or star of size at least three contains only its own kind among these two.

An **ordinary ray** has one variable arm, always a path or always a star, and fixed remaining arms of size three. Write $R_j$ for its shape of cost $b+j$, $j\ge0$. Its **base** is $R_0$. Each positive member determines its ray. Two rays have no comparable positive members unless they are identical. A positive member contains exactly the members of its ray up to its cost, including its unique base. In fact the large arm is forced to the only sufficiently large slot, and all other slots are minimum arms. Each base supports at most two rays, one per kind of minimum arm occurring in it.

For a tree $T$, let $\rho(T)$ be the largest number of vertices in any path or star embedding in $T$. This is the maximum of the number of vertices on a longest root-to-leaf path and one plus the largest number of children at any vertex. The latter identity follows by separating the images of the leaves into distinct child branches. Put $\delta(T)=|T|-\rho(T)$. For a move $X$ at cost $b+q$ put
$$
\delta(X)=q-\max_i(\rho(X_i)-3),
$$
over the nonsingleton arms. This is the number of vertices that must be removed to reach a largest ordinary ray member. In particular $\delta(X)=0$ describes exactly the ordinary members at positive excess.

Live shapes are downward closed among eligible moves. Every arm can be pruned to any positive size up to its size, by deleting leaves. A higher live cost therefore witnesses all intermediate costs, proving case 1 by playing all live shapes in decreasing cost order. Distinct shapes at equal cost cannot embed.

**Preserving a defect under pruning.** Suppose $q>20$, $1\le c\le 6$ and $\delta(X)\ge c$. Some shape of cost $b+q-1$ below $X$ still has defect at least $c$. If the defect exceeds $c$, any eligible one-vertex pruning works, since no largest embedded ray can grow. Otherwise the extremal ray has a variable arm on $l=q-c+3$ vertices. Its containing arm $T$ has at most $l+c$ vertices. All other arms have at most $3+c$ vertices. We can reduce every extremal witness in $T$ simultaneously.

* If $T$ contains an $l$-vertex star, its centre has $l-1$ children. There is a leaf among them since there are at most $c$ other vertices beyond the centre and its children. This is the only vertex of that degree, by counting edges. A path has at most $c+2$ vertices since it uses at most one of those children. Delete a leaf there.
* Otherwise take a longest path of $l$ vertices. At most $c$ of its vertices branch. Among its first $c+1$ vertices some vertex is unary. Every longest path goes through that vertex. Indeed a path diverging earlier would have at most $c+1$ common vertices and at most $c$ further vertices. Suppress this unary vertex, using its child as the new root if necessary. This reduces the maximum path length and cannot increase any degree.

Here $l>2c+1$ and $l>3+c$ by the bounds on $q,c$. Both operations preserve the required embedding and give the claim. In particular a defect in the full layer cannot be bypassed by a higher surviving move of at least the same defect.

Every earlier prefix move costs at most $s-1$. Hence a live ordinary member $R_h$ forces the entire ray to be live. Indeed every eligible predecessor below cost $s$ of a longer member already embeds into $R_h$. The same argument works at $R_{h-1}$.

## 2. Only ordinary rays in the full layer

If all full shapes are ordinary, all higher shapes are ordinary by the pruning claim with $c=1$. Every higher ordinary member prunes to the full member of its own ray. Thus the infinite part consists exactly of the $q$ detected rays. Group them by their bases. Let $r$ be the number of singleton groups, $j$ the number of double groups, so $q=r+2j$.

There are $D=C-q(h-1)-(r+j)$ shapes outside these rays. All cost below $s$ and none embeds in a ray member. Initialize $y=h+D$. Apply
$$
y\gets 2y+1\quad r\text{ times},\qquad
y\gets 4y+1\quad j\text{ times}.
$$
Then **$m=y-h$**. For a single ray this reduces to $2C+1-h$ as in Counting.

Play the outsiders first in decreasing cost order. Handle each singleton group before the double groups. Within a group play each positive chain separately from the current excess allowance down to 1. This doubles the excess allowance once per ray. Finally play the common base for one extra move. Base comparisons cannot cross groups.

For the converse, every positive chain must be visited in an optimum. Its cost-$s$ member is live and affordable, hence compulsory by insertion. Alternatively, insert it just before the first selected predecessor if it is missing, or append if there is no predecessor. List the rays by first positive visit. A ray contributes at most the excess allowance at that visit, since its subsequent positive indices strictly decrease. After $a$ such first visits, at most
$$
\min(a,r)+\left\lfloor\frac{\max(a-r,0)}2\right\rfloor
$$
bases can have appeared. A base forbids all future visits to its group, and each completed double group costs two first visits. The displayed bound is attained at every stage by the proposed order. Induction over the first visits now bounds the total positive terms of the first $a$ rays by the construction. For the next ray use $h+D$, the preceding positive lengths and the displayed base count as the upper bound on its starting excess. This comparison already allows all outsiders from the start. Adding all bases and outsiders proves the converse.

## 3. One ordinary ray and one ladder

The following are the simple one-defect families. Each ladder has one shape $L_i$ at every cost $b+i$ for $i\ge e$. The associated ordinary ray is denoted by $R$. A satellite, when present, is one extra shape below every ladder member. It never embeds in an ordinary member of $R$. Write $j$ for its number, zero or one.

| Ladder | Associated ray | $e$ | $j$ |
| --- | --- | ---: | ---: |
| Replace one arm of size $i+3$ by $U(S_{i+2})$ or by $S_{i+2}$ with one leaf extended | A variable star | 1 | 1 |
| Replace one arm of size $i+3$ by $U^i(S_3)$ or $[P_1,P_{i+1}]$ | A variable path | 1 | 1 |
| One pure arm of size $i+2$ and another of size 4 of the same kind | Extend the first arm and reduce the second to size 3 | 2 | 0 |
| One pure arm of size $i+2$ and another of size 4 of the other kind | Extend the first arm and reduce the second to size 3 | 2 | 1 |

All unmentioned arms are fixed and minimal. A pure arm means a path or a star. In the first two rows the satellite is the other minimum shape obtained by changing the variable arm's kind at size three. In the last row the satellite has the first arm reduced to size three and the second still of size four. In particular the base $R_0$ embeds into this last satellite. With equal kinds that move is already $R_1$.

**Predecessor lists.** Below $L_i$ the eligible shapes are exactly
$$
L_e,\ldots,L_i,\qquad R_0,\ldots,R_{i-1},\qquad
\text{the satellite if present}.
$$
For the unary parent over a star, a branching shape is either a star or has that one parent. The only extra path is $P_3$. For the star with one elongated leaf, a nonstar retaining the branching point can keep at most that one extended branch. The only extra path is again $P_3$. In the path cases, the unique fork either stays at the end of a possibly shorter stem or has one short and one possibly shorter path below it, respectively. The only extra star is $S_3$. In the two-arm cases prune the short variable arm to three or keep its four vertices, and shorten the other freely. With equal kinds sort these two sizes. Each original minimum slot can receive only its exact shape. These observations also cover embeddings by moving the root.

Thus a full ladder member forces the whole ladder to survive. Every predecessor of cost below $s$ of a higher member already embeds in it. Its main ordinary ray survives too, by $R_{h-1}$. Different ladders have distinct shapes at excess at least three and no such shape embeds in another ladder, by the lists above. The two path and two star constructions at the top of the table have different root arities or stem lengths at these costs.

Suppose exactly $R_h,L_h$ occur in the full layer. There is no higher survivor with defect at least two, by Section 1. We verify that the list accounts for every higher shape as well. A shape of defect one either has one pure large arm and one size-four arm, or has one large arm obtained by adding one vertex to a pure tree. In the first case a size-four arm that is neither a path nor a star can be left in place while shortening the large arm to the full layer. This gives a shape outside the table. Otherwise the shape belongs to one of the bottom two rows.

For an arm one vertex larger than an embedded star, the extra vertex can be above the centre, on a branch, or another leaf. The last option is pure. For a path with one vertex left over, the unused vertex must be a leaf off a longest path. This gives
$$
U^a([P_1,P_c]),\qquad a\ge0,\quad c\ge1.
$$
The cases $a=0$ or $c=1$ are in the table. An interior case $a\ge1,c\ge2$ can be shortened to any sufficiently large prescribed smaller size while keeping those inequalities. At the full layer it is distinct from all listed ladders. Hence only the indicated ladder and ray can survive higher, since all other families would leave a different full shape. A higher ordinary ray must already be visible in the full layer.

There are $D=C-h-(h-e)-j$ outsiders. All are affordable. None embeds into any ladder member, ordinary member or satellite. Put $H=h+D$. Play all outsiders in decreasing cost order, then the ladder from $H$ down to $e$, then the satellite if present, then the whole ordinary countdown from the new allowance. This gives
$$
\boxed{m=4C-5h+2e+3-2j}.
$$

For the upper bound, let $l$ be the number of ladder moves. If the first move on the two chains is on the ladder, its index is at most $H$ because no satellite can precede it. If the ordinary chain starts first at index $a$ and any ladder move follows, then $a\le H$ for the same reason and that ordinary move forbids ladder indices greater than $a$. Either way $l\le H-e+1$. There are at most $h+D+l+j+1$ ordinary terms by the allowance at the first such term. The bounds give the displayed answer, including if one chain is omitted.

## 4. A fixed linear lower bound for large defects

For a tree $T$ on $n$ vertices let $D(T)$ count all shapes of nonempty rooted trees embedding into it, including itself and allowing the root to move. For $1\le k\le7$ we prove
$$
\delta(T)\ge k-1\quad\Longrightarrow\quad D(T)\ge kn-C_k,
\qquad C_1=0,\quad C_2=4,\quad C_k=4C_{k-1}+3000\ (k\ge3).
$$
The constants are intentionally oversized. This argument can use larger fixed ranks by changing the constants.

The first case follows by pruning. In the second case a tree that is neither path nor star has at least two shapes at each size from 3 through $n-2$, using the existing [RayShape.criterion](https://github.com/donutdan4114/tree-3/blob/ba9c5c3106faf3ed04aacfb18860bb86261170eb/TreeThree/RayShape.lean). For $n\le4$ the one-per-size estimate suffices. For $k\ge3$ use induction on $k$ and, at fixed $k$, on $n$.

### Unary root

Write $T=U(S)$. Count the leaf, the unary extensions of every shape below $S$, and every shape below $S$ with branching root. These sets are disjoint. The height in vertices of $S$ is at most $|S|-(k-1)$. Stripping its initial unary stem preserves the difference between size and height, so the remaining branching core has size at least $k+1$. Retaining its root and two children, then adding further vertices in ancestor order, gives a branching-root shape at every size from three through the size of the core. There are at least $k-1$ of them. If $\delta(S)\ge k-1$, the induction hypothesis on $n$ gives the result.

Otherwise $\delta(S)=k-2$, since $\rho(S)\le\rho(T)$. Its extremal ray must be a star by the height bound. Its size $n-k+1$ gives at least $n-k-1$ branching-root stars. The leaf and the unary extensions using the rank $k-1$ estimate now give
$$
D(T)\ge 1+(k-1)(n-1)-C_{k-1}+n-k-1\ge kn-C_k.
$$

### Many children

Let the root have $m\ge2k-1$ children, with sizes $1+e_1\ge\dots\ge1+e_m$. Put $q=\sum e_i=n-1-m$. The root star gives $q\ge k-1$. For root degree $j$ keep the $j$ largest children and prune them independently to achieve every extra total from zero through $e_1+\dots+e_j$. Root degree and size distinguish all the choices counted here. Including the leaf gives
$$
D(T)\ge1+m+\sum_{j=1}^m\sum_{i=1}^j e_i
       \ge1+m+(m+1)q/2.
$$
The second inequality uses the prefix average of a decreasing sequence. For $q\ge2(k-1)$ this gives $kn-D(T)\le2k(k-1)$, since $k-(m+1)/2\le0$. For $k-1\le q<2(k-1)$ all nonzero extras occur among the first $q$ children. Each degree from $q$ through $m$ gives at least $k$ choices, so $kn-D(T)\le 2kq$.

### Between two and $2k-2$ children

Write $a\ge c$ for the two largest child sizes, $S$ for a largest child and $r=n-1-a$ for the total size of the others. First suppose $c\ge k-1$. Count the leaf and $a$ choices with unary root. At each degree from two through $m$, keep two children at sizes $1\le j\le c$ and $j\le l\le a$, filling the other slots with leaves. The sorted sizes recover the two choices. Thus
$$
D(T)\ge1+a+(m-1)c(a-(c-1)/2).
$$
Use $n\le1+a+(m-1)c$. The coefficient of $a$ in the resulting upper bound on $kn-D(T)$ is $k-1-(m-1)c\le0$. Substituting $a=c$ gives
$$
kn-D(T)\le k-1+(k-1)c+(m-1)c(2k-1-c)/2.
$$
For $c\ge26$ this is at most $6+6c+c(13-c)/2\le6$. For $c<26$ it is less than 500, using $k\le7$, $m-1\le11$ and $c(13-c)\le43$.

It remains to consider $c\le k-2\le5$, so $1\le r\le55$. We can combine **each** shape of size greater than $c$ below $S$ with any total from zero to $r$ in the other slots. A zero slot is simply omitted. The unique largest child then identifies the shape and the remaining size identifies the chosen total. The root remains present even when it is unary.

If $S$ is a path, $T$ contains a path on $a+1$ vertices and $r\ge k-1$. This gives $k(a-c)$ choices. If $S$ is a star then $r\ge k-2$. We get $(k-1)(a-c)$ choices plus at least $a-2$ standalone stars on three or more vertices in $S$. For this last count use only large children of size at least two, as ensured by the strict bound $>c\ge1$. The new root above such a child rules out a standalone star. Both estimates suffice since $n-a\le56$.

If $S$ is neither, $\delta(S)\ge\max(1,k-2-r)$. Put $l=\max(2,k-1-r)$, so $2\le l<k$ and $(r+1)l\ge k$. Indeed, on $1\le r\le k-3$ the concave product $(r+1)(k-1-r)$ has minimum $2(k-2)$ at the endpoints. Beyond this range use $2(r+1)\ge k$. Use $j=\lceil k/l\rceil\le\min(4,r+1)$ totals. At most 341 small shapes are discarded per total, since unlabelled rooted trees on $u$ vertices have at most $4^{u-1}$ shapes by ordering the children and using a balanced-parentheses traversal of the edges. Sum this estimate through size five. Thus
$$
D(T)\ge j(la-C_l-341)\ge kn-7\cdot56-4(C_{k-1}+341)\ge kn-C_k .
$$
This completes the tree induction.

### Moving to Pair and Three

For an eligible move $X$ of cost $b+q$, write $D_*(X)$ for the number of eligible predecessors including itself. Then, with $A=8\,000\,000$,
$$
1\le k\le7,\quad \delta(X)\ge k-1
\quad\Longrightarrow\quad D_*(X)\ge kq-A.
$$
The rank one case follows by pruning. Sort the arm excesses above three as $a\ge c\ge f$, taking $f=0$ for Pair. If $c\ge k-1$, hold the last excess at zero and take all sorted choices $0\le j\le c$, $j\le l\le a$ in the other two. Their number is $(c+1)(a+1-c/2)$. Since $q\le a+2c$, the coefficient of $a$ in the deficit is nonpositive, giving the upper bound $3kc-(c+1)(c+2)/2$ for $kq-D_*(X)$. This is below 200.

If $c\le k-2$, write $r=c+f\le10$ and $S$ for the largest arm of size $a+3$. Then $\delta(S)\ge k-1-r$. Put $l=\max(1,k-r)$, and $j=\lceil k/l\rceil\le\min(k,r+1)$. For the latter inequality use $(r+1)(k-r)\ge k$ on $0\le r\le k-1$ and $r+1\ge k$ afterwards. Pick $j$ distinct totals of excess in the other arms, realized by independent pruning, and restrict the largest arm to sizes greater than $3+c$. This discards at most $\sum_{i=0}^7 4^i=21845$ shapes for each total. The unique largest arm makes all choices distinguishable. Since $C_7=1027096$,
$$
D_*(X)\ge j(l(a+3)-C_l-21845)\ge kq-7\cdot10-7(C_7+21845)>kq-A .
$$

## 5. Why the test must succeed

Assume $m<7h-5A$ and global optimality. We have $h>5A/7$, so changing a bounded number of vertices or turns below never approaches the small-size cases. If the full layer is empty we are done. Otherwise let $X$ be any full survivor.

**Looking back a bounded number of moves.** For $0\le l\le5$ put $H=h-l$ and consider the prefix shortened by $\min(l,p)$ moves. Its next allowance is at least $b+H$. Every move we previously knew to be live is still live. The earlier optimal remainder has length at most $m+l$, by global optimality. If $p<l$, the shortened prefix is empty, so no blockers must be checked. Otherwise its blockers cost at most $b+H-1$. At this earlier point it suffices to show that a ray or ladder member of cost $b+H$ survives in order to obtain the entire corresponding infinite family, by Sections 1 and 3.

Two useful comparisons now follow. Let $D$ count affordable live shapes of cost at most $b+H$ outside the indicated families, including their bases and satellites among the families. The predecessor lists show that the outsiders cannot enter any member of those families.

* With one ordinary ray, play the outsiders, then the ray. This gives $m+l\ge H+2D+1$.
* With two ordinary rays, or one ladder with its main ordinary ray, play the outsiders, count the first positive ray or ladder down from excess $H+D$ through 2, then play the other ordinary ray down through zero. This gives $m+l\ge3H+4D-1$. In the ladder case the ladder must go first. At most $2H+2$ shapes through excess $H$ belong to the indicated families.

These two inequalities yield exclusions that we will use several times.

1. If there is one unbounded ray at the earlier point and at least $4H-A$ live shapes through excess $H$, the first inequality gives $m\ge7h-2A-8l-1$, a contradiction.
2. If both families in the second inequality are available and there are at least $3H-A$ live shapes through excess $H$, it gives $m\ge7h-4A-8l-9$, also a contradiction.

### Excluding large defects

For $\delta(X)\ge6$, Section 4 with $k=7$ already gives at least $7h-A$ affordable live moves. All can be played in decreasing cost order.

For $3\le\delta(X)\le5$, look back $l=\delta(X)$ turns. An ordinary ray predecessor of $X$ has excess $H$ and is unbounded there. Prune $X$ down to excess $H$ preserving defect at least three by Section 1. Section 4 with $k=4$ supplies the first exclusion.

For defect two we will use a witness of two infinite families or a larger count. The same witness is useful for an interior one-defect path.

### An interior side branch

Write $V(a,c)=U^a([P_1,P_c])$ for $a\ge1$, $c\ge2$, so $n=|V|=a+c+2$. The predecessors include every path of size one through $n-1$ and all
$$
V(i,j),\qquad 0\le i\le a,\quad 1\le j\le c .
$$
The latter are distinct by the depth of their unique fork and their size. Their number is $(a+1)c$. Since both factors are at least two this is at least $2((a+1)+c-2)$. If $a\ge2,c\ge3$ it is at least $3((a+1)+c-3)$. This follows by expanding the product after subtracting two or three from the factors. With the paths included we get at least $3n-7$ or $4n-13$ tree shapes, respectively.

Suppose $X$ contains an eligible move whose only nonminimal arm is $V(a,c)$ and whose excess is $h$ or $h-1$. Look back $l=2$ turns. Shorten this arm down to excess $H$ preserving $a\ge1,c\ge2$, or preserving $a\ge2,c\ge3$ when both originally hold. This is possible since the total is large. Discard the sizes one and two and keep the other arms unchanged. The remaining shapes are distinct by cancellation of the common fixed multiset of arms. Thus the count through $H$ is at least $3H-A$, or at least $4H-A$ in the stronger case. The longest path in the original arm gives an ordinary member of at least excess $H$, so the stronger case is excluded by the first comparison.

Otherwise $a=1$ or $c=2$. If $a=1$, suppress that vertex to obtain $[P_1,P_c]$. If $c=2$, shorten the path below the fork to a leaf, obtaining $U^a(S_3)$. Either gives a simple ladder member of at least excess $H$ alongside the main ray. The second comparison excludes this case too.

### Excluding defect two

Let an ordinary ray attaining the deficit use a path or star of size $h-2+3$. Keep it in its arm. There are exactly two surplus vertices relative to this ordinary member. Look back $l=2$. By pruning $X$ down to excess $H$ with defect at least two, Section 4 with $k=3$ gives at least $3H-A$ live affordable shapes there. Its main ray is available.

If another arm has size at least four, prune it to size four and the remaining short slots to size three. A size-four path or star gives a ladder with both enlarged positions. A size-four arm of neither kind contains both a path and a star of size three, giving two distinct ordinary rays by pruning that arm in two ways. In either case the two-family comparison applies. The main ray in this argument may be chosen after pruning the other arms.

Otherwise the two surplus vertices lie in the large arm. For a largest star, either its centre has an ancestor or some branch below it can retain an extra edge. Keeping just one extra vertex gives $U(S_{h+1})$ or a one-leaf elongation of $S_{h+1}$. Indeed, if the centre is the root and all branches are single leaves, there is no surplus. For a longest path, retain one child off the path at a branching point. The result is $V(a,c)$ with $a\ge0,c\ge1$. If $a=0$ or $c=1$ we have a simple ladder. Every simple ladder obtained this way has excess $h-1$ and hence supplies a ladder at $H$. Use the two-family comparison. All remaining cases are excluded by the interior side branch argument.

### Defect one and the number of families

A full member of defect one with a nonpure size-four arm and a separate large pure arm gives two ordinary rays at excess $h-1$, by retaining either minimum shape in that size-four arm. It also gives at least $h-2$ nonordinary predecessors, keeping the nonpure arm and shortening the other arm through every size from four upwards. To see the count bound directly, at excess at most $h-1$ the two ordinary rays each contribute $h-1$ positive members **through that excess**, and the nonordinary shapes contribute at least $h-2$ more, obtained by taking the pure arm sizes from four through $h+1$. These shapes already give at least $3(h-1)-A$. Look back one turn and use the second comparison. The alternative defect-one shape with an interior side branch has already been excluded. Thus every remaining full member is ordinary or a simple ladder. A live simple ladder forces its associated ordinary ray, including its full-layer member, as shown earlier.

Finally, if a ladder occurs and at least three families occur in all, take three including an ordinary ray and put any ladders first. Different positive lines cannot embed into one another, and no ladder member of excess at least three enters another ladder or any ordinary member. For the first two families count down from the current excess through three, then count down an ordinary ray from the resulting excess through zero. The lengths are $h-2$, $2h-4$ and $4h-5$. Their sum contradicts $m<7h-5A$. This leaves exactly the alternatives of the test. In this last comparison one can also exclude three purely ordinary rays, though Section 2 handles any number of them.

## 6. Checks and limitations

The existing verified ingredients include the one-tree uniqueness criterion, the insertion lemma and the former one-ray calculation. The multi-ray count, the ladder count, the large-defect argument and the new threshold here remain paper deductions. A separate in-memory finite calculation compared the ladder formula to all interleavings in the abstract two-chain game for $3\le h\le17$, zero through five independent outsiders, and all three $(e,j)$ pairs, for 270 cases. The program used exact residual states with upper indices 100000 before either chain was touched. The first visit to either chain in these samples occurs far below that bound. The supplementary calculations were exploratory.

An additional finite check generated tree predecessors by deleting leaves and suppressing unary vertices, including the root. It compared the resulting eligible arm multisets with the predicted predecessor lists in Section 3 for Pair and Three, both kinds of ray, every multiset of fixed minimum arms, every ladder construction, and $e\le i\le27$. All 852 parameter choices agreed. A third check compared the group order in Section 2 against all permutations of up to six ray visits, with each base taken at the last visit to its group. The 192 settings covered all group counts with $r+2j\le6$, $D\in\{0,1,2,9\}$ and $h\in\{3,6,21\}$. These are finite checks only.

The cutoff makes no assumption that a narrow suffix must have a full-layer member. An empty layer remains possible under this argument. These formulas do not by themselves identify the early prefix, compute its live count, or improve either global bound.
