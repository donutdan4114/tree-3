# A finite product identity for TREE(3)

[Horizon.packed](TreeThree/Horizon.lean) proves an equality between Friedman's TREE(3) and an expression using integer arithmetic, finite products, and tests on individual pairs of trees. Its inputs include no unknown tower height or game maximum. **The formula encodes the search.** Its product has not been evaluated at the full horizon. This identity leaves the exact-evaluation objective open.

## The horizon

Let $N=\min(B(P_3,1),B(D,3))-1$ using the notation of [UpperVerified.md](UpperVerified.md). These two bounds are proved independently of the identity below. The same formula works with any $N\ge\mathrm{TREE}(3)$.

## Local factors

For each turn from 1 to $N$, make a list of the numbered three-colour meet trees whose size is at most the turn. [Alphabet.lean](TreeThree/Alphabet.lean) uses tables on finite initial segments. Give each tree score 1. Include a stop symbol of score 0 in each list. Two choices in chronological order are compatible if the second is a stop, or if both are trees and the first cannot embed into the second.

There is one test per turn and per possible choice $a$ there. Each choice $x$ in each list contributes to this test as follows.

* Before the test turn it contributes zero.
* On the test turn it contributes $N$ when $x$ and $a$ are both stops or when $x$ embeds into $a$. It contributes zero otherwise.
* After the test turn it contributes 1 when $a,x$ are incompatible and zero otherwise.

The totals are at most $2N$. All totals are at most $N$ precisely when the choices are compatible. A violation is caught by setting $a$ equal to the actual move. In the reverse direction transitivity rules out false positives when $x$ embeds into another $a$. This is [Conflicts.exact](TreeThree/Conflicts.lean).

Number the tests $j=0,\ldots,m-1$. Set $b=3N+1$. For a single possible move make a pair $(s,e)$ with its score $s$ and $e=\sum_j b^j c_j$ where $c_j$ is its contribution to test $j$. Each turn gives a factor list of such pairs. For each test $j$ add one more factor list containing $(0,d b^j)$ for $0\le d\le N$. These extra choices can raise the total of each test to exactly $N$ if and only if it is at most $N$. No carry is possible in base $b$. Let $\mathcal F$ be the resulting list of factor lists and $A=\sum_{j=0}^{m-1} N b^j$.

## Extracting the value

Set $w=1+\sum_{F\in\mathcal F}|F|$ and $L=w(N+1)$. Form the positive integer

$$
Z=\prod_{F\in\mathcal F}\left(\sum_{(s,e)\in F}2^{ws+Le}\right).
$$

Then

$$
\mathrm{TREE}(3)=
\left\lfloor\frac{\left\lfloor\log_2\left(
\left\lfloor Z/2^{LA}\right\rfloor\bmod 2^L
\right)\right\rfloor}{w}\right\rfloor .
$$

Indeed each term in the expansion chooses one entry from every list, adding scores and exponents. The total number of terms is less than $2^w$, so multiplicities never carry between score positions. The $L$-bit block at $A$ contains the counts of plays of every possible score. The all-stop choice ensures that this block is positive. The highest occupied position gives the greatest legal length. [DigitProduct.extract](TreeThree/DigitProduct.lean) proves this arithmetic claim, [DigitSlack.correct](TreeThree/DigitSlack.lean) proves the test adjustment, and [Packed.formula](TreeThree/Packed.lean) combines them with the game.

The stand-alone checks evaluate horizons 0 and 1 to 0 and 1 respectively. Memory for the full product is far beyond practical capacity. Its arithmetic form removes the need to traverse a search tree in the statement, while the counts in the product still depend on the whole collection of plays.
