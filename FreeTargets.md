# Two free middle targets

**Later result.** [A different argument](MiddlePairs.md#which-targets-are-now-compulsory) verifies a larger range with no size limits on the two free arms. It uses the product division. The independent route below retains its draft status.

**Draft, 24 December 2026 UTC.** Extend the [family $EYM$](Elongated.md#a-delayed-family-and-the-third-triple) to two variable targets, independently of [the third move](ThirdStar.md). Use the same actual uncapped Three game, $m=2^{48}-1$, $d=m-1$, $t=3m+2$, $K=2^{999t}$. The three arm sizes are at least three and sum to at most $t+i$ from index zero. Comparisons are unordered moving-root meet-preserving injections. Keep the notation $A,E,Y,U$ from those notes.

**Proposed result.** Whenever $M,N$ both miss $E$ and each has size at most $2^{590}$, no blocker of $EMN$ occurs before $K$ in any optimum. In particular the unique upper arm at indices $2$ through $t-1$ cannot be the plain star $E$. Otherwise take the two actual middle arms as $M,N$. Both have sizes below $2t$ and the move would block itself.

The first two moves $AEE,YYY$ miss $EMN$. If a subsequent move blocks it at index $p<K$, use the [same preliminary play](Elongated.md#what-replaces-an-early-blocker) and $2^{600}$ decreasing copies with unary parents on the last arm. For the low case keep the usual image. With a high unmarked arm $T$ and other arms $V,W$, use $(U(T),[Y,V],[Y,W])$. The first arm remains unmarked. It receives $U(A)$, so cannot enter $E$. Neither remaining arm enters $E$ either.

A fully marked residual triple has one upper arm $W$ missing $Y$ and two middle arms $T,V$ receiving $Y$. At least one, say $T$, misses $H=[M,N]$. Otherwise $EMN$ enters. Encode $W$ using [WordObstruction.escape](TreeThree/WordEscape.lean), obtaining $c(W)$ missing $E$ and the fixed two-elongation marker $P$. Put
$$L=[P,H,Y],\quad G=[L,L],\quad R=[G,G],\quad S=[G,c(W),[L,T]].$$
Use $(E,S,[R,V])$ before padding. Here $S,[R,V]$ miss $E$ and receive $Y$. The literal upper $E$ misses $Y$ and cannot receive a larger upper, excluding the preliminary play. This also separates the marked type from the preceding image in both directions.

Both $T$ and $c(W)$ miss $L$. Hence $[L,T]$ misses $G$ and $S$ misses $R$ by [double-marker exclusion](TreeThree/MixPair.lean). The final fork must match its counterpart. Cancel $R$ to recover $V$ even if $V$ itself receives $R$. In $S$ the inner fork cannot enter the encoded upper. Thus $c(W)$ matches its counterpart and cancellation of $L$ recovers $T$. Use branching roots to strip padding.

The marked price is $|c(W)|+|T|+|V|+15m+43+7(|M|+|N|)$. This fits the same linear fee, since $|c(W)|\le d|W|$. A possible way to remove the size bounds is to retarget to the two actual arms fitting $M,N$ in the early blocker. Their combined size is at most $t+p$. This would require charging the fixed fee against the running allowance even for small old moves. It remains unchecked.

[Independent review](PRIOR_ART.md#two-free-middle-targets)
