# The first two choices after the stars

**Finite calculation, 24 December 2026 UTC.** The [first move](StarOpening.md) and [high-arm condition](TreeThree/StarHigh.lean) are Lean theorems for the actual uncapped Three game. The enumeration below uses those theorems. It has no Lean certificate. A candidate means only that it passes the stated necessary tests.

Let $t=3m+2$ with $m=2^{48}-1$, $A=S_m$, $E=S_{m+1}$ and $X=(A,E,E)$. Stars here count vertices. At costs $t+1,t+2$ the second and third moves $Y,Z$ use the full allowances by [Second.threeCosts](TreeThree/SecondThird.lean). Each arm contains $A$ by [StarHigh.high](TreeThree/StarHigh.lean). From $(A,A,A)$ these moves can therefore be reached by adding just three or four vertices respectively.

A one-vertex growth adds a leaf or a unary vertex, including above the old root. For completeness, identify the earlier tree with its meet-closed image. If any target vertex lies outside the paths joining that image, a leaf can be pruned there or a unary root dropped above the image. Otherwise an extra vertex on the joining paths cannot branch, since it would be the meet of two image vertices. Contract a unary vertex in that case. Repeating recovers the source. Apply this argument on matched arms independently.

## A finite list at the actual input

[after_stars.py](tools/after_stars.py) uses [compressed.py](tools/compressed.py) to store a child type with its multiplicity. It computes at $m$ itself. Siblings and the three arms are unordered. Write $U$ for adding one unary parent.

| Extra vertices on the arms of $Y$ | Candidates after excluding extensions of $X$ |
|---|---:|
| 0, 0, 3 | 26 |
| 0, 1, 2 | 24 |
| 1, 1, 1 | 7 |

The three-step expansion gives 63 shapes, of which six are excluded. At the next cost there are 253 shapes with all arms high. Exactly 30 already contain $X$. All shapes with a low arm at that cost are compulsory by [StarHigh.forced](TreeThree/StarHigh.lean). Among the remaining 223 high shapes, the additional omissions are the one-vertex extensions of $Y$ outside the cone of $X$. The 57 resulting sets are distinct and have between 4 and 14 members. Each of the 223 shapes occurs in one to four of those sets. This fixes a finite set of questions about the next layer. It gives no method of answering all of them.

## A loss bound independent of the frozen games

For each $Y$, let $Z$ run over those of the 223 shapes still available. There are 12,156 pairs in this test. Write $D$ for one step of extension. After $X,Y,Z$, every surviving eligible shape through $t+3$ is immediately affordable. It must occur in the optimum by [insertion](TreeThree/Insertion.lean). Thus the total number of omissions through this cost is

$$|D(X)| + |D^2(X)\cup D(Y)| + |D^3(X)\cup D^2(Y)\cup D(Z)|.$$

The computed range over the pairs is 201 to 305. The minimum splits as $6+34+161$ and requires three copies of $U(A)$ on move two. The two third moves attaining that finite minimum are $(A,A,S_{m+4})$ and $(U(A),U(A),S_{m+2})$. This agrees with the constrained cases in [Lookahead](Lookahead.md) and excludes its proposed overall loss of 199 for a longest **uncapped** play. No conclusion that either minimizing pair attains a longest uncapped play follows.

Run `python3 -B tools/after_stars.py` from the project root. [Searches and limitations](PRIOR_ART.md#after-the-stars).
