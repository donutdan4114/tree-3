# Which comparisons change when chains become stars?

**Status.** This is a proof on paper with an independent finite check. It concerns adjacent sizes in two particular fourth-move continuations of D. The formulas have no Lean verification yet. They do not establish which fourth move is optimal.

## The two games

Use [the D colour game](Single.md), so every tree contains 0. Each 0 is a leaf or has one child with an entirely green subtree. Call that green subtree the payload and allow size zero for an absent payload. The other green vertices are the **outer green vertices**.

- After $F=01(1,1)$ each payload is a chain. Call this family $C$.
- After $L=0111$ each payload is a star, possibly empty or a singleton. Call this family $S$.

Replace each payload in $C$ by the same-size payload in $S$. This gives a bijection $\tau$ preserving size, zero count, and the outer structure including the locations of the zeros. At payload sizes 0, 1 and 2 the replacement does nothing. Children are unordered throughout. We count isomorphism types.

For a tree $X$ in $C$, let $d_C(X)$ count the trees of size $|X|+1$ in $C$ into which $X$ embeds. Define $d_S$ similarly. Two vertices are in the same orbit when an automorphism of the coloured tree sends one to the other. Put

* $c(X)$ equal to the number of orbits of outer green vertices whose entire descendant subtree including that vertex is a green chain of size at least three,
* $s(X)$ equal to the corresponding number for entirely green stars of size at least three.

**Claim 1.** The exact change in the number of one-vertex extensions is

$$
d_C(X)-d_S(\tau X)=c(X)-s(X).
$$

**Claim 2.** Every target $Y$ and its partner $\tau Y$ have the same number of source neighbours one size smaller. Under the identification by $\tau$, the number of lost edges at this target equals the number gained. If $Y$ has one zero, both numbers are zero. If $Y$ has at least two zeros, each number equals the number of orbits of zeros carrying payloads of size at least three.

## Proof

**Equal zero counts.** An embedding preserves and reflects ancestry, since ancestry is expressed by the meet. It matches all zeros bijectively in this case. A source vertex outside the payloads must therefore stay outside the payloads. Each payload compares to its paired payload by size alone in both versions. Keep the outer embedding and replace each internal comparison by an embedding of the new payloads. Cross-branch meets are unchanged. This works in reverse too, including when the root moves.

**One extra zero in the target.** The embedding omits exactly one vertex since sizes differ by one. It must omit a zero. Conversely, deleting any zero and splicing up its unique child if present preserves all meets among the remaining vertices. A deleted zero cannot be the meet of incomparable vertices. The only excluded deletion would leave no zero at all.

Deletions at two zeros yield isomorphic results exactly when the zeros are in the same orbit. To see the nontrivial direction, compare at their lowest common ancestor. Its two affected child subtrees, say $A,B$, become $A',B'$ under the respective deletions. At every higher ancestor the unchanged siblings can be cancelled in the multiset of children. At the separating ancestor cancel the other children to get $\{A',B\}=\{A,B'\}$. Here an absent child can be represented by a null symbol of size zero. Since the altered child lost one vertex, this forces $A=B$ and $A'=B'$ up to isomorphism. If the altered child was a zero root, it is the only zero in that subtree. Otherwise descend into the equal child types and repeat. This constructs the required automorphism, using swaps of isomorphic children.

The map $\tau$ preserves these orbits since every payload of a given size has a unique type on each side. Thus deletion gives equal total counts. Deleting a zero with payload size at most two commutes with $\tau$. For a larger payload it exposes a green chain in one game and a green star in the other. No deletion at some other zero can repair that discrepancy. The multiset of payload sizes remaining after deletion determines the size removed. For a removed size of at least three the number of branching outer green vertices increases by one on the star side and by zero on the chain side. The parent retains its child count. This proves Claim 2.

**Invert the deletion.** To add a zero to a source containing at least one zero, either attach a new zero leaf to an outer green vertex, or insert a unary zero just above an entirely green subtree of the required payload type. These operations account for every one-size comparison with different zero counts. The multiset of payload sizes specifies which size was added, so leaf additions and nonempty insertions cannot coincide.

For a fixed operation, different sites give the same target exactly when they are in the same vertex orbit. For sites in different branches use the same cancellation argument, now with one vertex gained. For sites on a common path, the higher site distinguishes the results. In the leaf case its degree increases only for an addition there. In the unary case its position becomes blue only for insertion there. Unchanged siblings above the site again cancel. This proves the orbit count. Leaf additions and insertions over payloads of size one or two are common to both games. Every other new edge contributes precisely one of the terms $c(X)$ or $s(X)$. Together with equal-zero comparisons this proves Claim 1.

## Consequences and checks

The degree difference is unbounded in both directions.

* Take a green root with a blue leaf and one green chain of length $r\ge3$ as children. The difference is $r-2$.
* Take a path of $k$ green vertices ending in a blue leaf. At each green vertex add one child subtree consisting of a green root with two green leaves. The added stars have different depths. The difference is $-k$.

Summing Claim 2 gives equal total edge counts at every adjacent pair of sizes. The edge sets still differ. For the first discrepancy, the target $1(0,0111)$ becomes $1(0,01(1,1))$. Removing its nonterminal zero switches the source neighbour from $1(0,111)$ to $1(0,1(1,1))$. [AfterD](AfterD.md#why-the-remaining-pair-needs-a-different-idea) uses the resulting degree histograms to exclude any uniform size-nonincreasing comparison-reflecting map.

[The checker](tools/d_payload.py) enumerates both models and computes embeddings directly using root matching and descent. It then checks both formulas against the orbit counts. Run `python3 -B tools/d_payload.py` from the repository root. The seven adjacent levels through size eight contain 849,805 ordered candidate pairs per model.

| Source size | Source types | Target types | Edges per model | Edges lost and equally many gained |
|---:|---:|---:|---:|---:|
| 4 | 14 | 44 | 103 | 0 |
| 5 | 44 | 142 | 418 | 1 |
| 6 | 142 | 477 | 1,666 | 7 |
| 7 | 477 | 1,625 | 6,596 | 34 |

A test worth pursuing is whether sets of **several** forbidden sources can be replaced together, comparing the union of their excluded targets across many sizes. Single-source counts ignore overlaps. The [earlier greedy counterexample](ResearchProfiles.md#4-losing-the-fewest-immediate-extensions-can-be-suboptimal) is a reason to test such a rule against full schedules.
