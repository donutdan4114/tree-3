# Multiplicities indexed by tuples

**Draft, 24 December 2026 UTC.** This concerns a lower bound only. Keep [the verified interval](Shift.md) unchanged. Use [the actual construction](GraftVectors.md), $x=281474976710652$, $t=3x+11$, $a=x+1$, $N=w(x)$, $G(z)=w^{[w(z)-1]}(z)$ and $L=G(10)$.

Every tree $A$ on at least eight vertices contains either a three-leaf star or a path on four vertices. Choose such a four-vertex marker $B$. A seed with $k=211106232532982$ copies of $B$ and no added leaf costs $3a+40+4k=6a+9$. Use $k-1,\ldots,0$ copies in subsequent phases with a fixed leaf.

At phase input $z$ set the tuple length $d=z$. For the star marker encode each tuple by a [binary spine](TreeThree/WordObstruction.lean) of paths of sizes one plus the digits, ending in a fork. For the path marker use a root above stars of degrees one plus the partial sums, including the empty sum. Both codes miss $B$ and reflect weak lexicographic order by equal length or sorted degrees. Add copies as children of $A$, largest tuple first. After a common prefix a source word greater than every remaining target word precludes an injection by [counting hits](TreeThree/VectorTag.lean).

Use [Band.op](TreeThree/BandGrowth.lean), $H_0(g)(z)=g^{[z]}(z)$ and $H_{n+1}(g)(z)=(H_n^{[z]}(g))(z)$, iterating a transformation of functions. At zero count the current word down from $z-1$ copies to zero, running the lower continuation at each count. At positive depth put $C_0=g$ and form $C_{j+1}$ using next digit $j$, depth one smaller and continuation $C_j$. Run $C_z$ at $z$. Fix the number of sibling groups at entry. Allow lower groups to reset their interior ranges at each new call.

At input $u\ge z\ge16$ each digit and multiplicity is below $u$. There are at most $u^{d+1}$ tuple children and each costs at most $u^4$. With allowance $3a+9+4k+w(u)$ it suffices to check
$$3u+2+u^{u+5}\le u^{u+6}\le 2^{u(u+6)}\le 2^{2^{u-1}}\le\mathrm{Spine.twos}(u)\le w(u).$$
Use [the tower bound](TreeThree/BandTail.lean) and [VectorRun.funded](TreeThree/VectorRun.lean) after each Pair row at $3u+7$ updates $u$ to $G(u)$.

Put $D(z)=H_z(G)(z)$. Write $K$ for the [old diagonal](TreeThree/VectorGrowth.lean), so $H_1(G)=K$. For $z\ge2$ the proposed comparison is
$$D(z)\ge H_2(G)(z)\ge H_1(H_1(G))(z)\ge K^{[z]}(z).$$
At $L\ge N+5$ the old $281474976710643$ phases fit with a call to spare. One further $K$ covers the original rows and the old reserve via the [five extra calls](TreeThree/VectorWidth.lean). The proposed Three guarantee is $4\ell+6$ with $\ell=G^{[N]}(D^{[k]}(L))$. To lift it to a strictly larger endpoint one must verify the whole local budget including the new jumps and the comparison for both terms of the maximum before rounding.

[Searches and review](PRIOR_ART.md#tuple-indexed-multiplicities)
