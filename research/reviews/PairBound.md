# Review of the shortened pair search

**December 12, 2026 UTC.** I found no gap in [PairBound.lean](../../ESC/PairBound.lean), SHA-256 prefix `8461f90600f9`. I ran Lean 4.36.0 on the file with appended `#print axioms` checks for `Mordell.small_symbol`, `linear_pair_bound`, `sol_iff_short_pair` and `conjecture_iff_pointwise`. Each reported only `propext`, `Classical.choice` and `Quot.sound`.

I refreshed the OpenAlex nonresidue search and the latest Zenodo records for [Kastoris](https://doi.org/10.5281/zenodo.24695011) and [Bebeshin](https://doi.org/10.5281/zenodo.24618672). Kastoris studies exact gcds and gives a necessary nonresidue condition for Type I. Bebeshin orders shifts by character. The argument here applies [the local sign lemma](../../ESC/Remaining.lean) directly to the quotient $d=(s+p)/(4ua)$ without assuming that $d$ is an exact gcd or squarefree.

## Hypotheses and both directions

The six Mordell classes force $p\equiv1\pmod8$, $p\equiv1\pmod3$, and nonzero square classes modulo 5 and 7. Reciprocity gives Jacobi symbol 1 for $2,3,5,7$, and multiplicativity handles the rest through 10. This step needs no primality assumption.

In the linear bound, $0<s<p$ and primality give $\gcd(s,p)=1$. Since $s+p=4uad>0$, the factors $u,a,d$ are positive, and $u\mid s+p$ gives $\gcd(s,u)=1$. The equality $sv=ap+u$ yields

$$s(a+v)=u(4a^2d+1).$$

Cancelling $u$ in divisibility by $s$ lets `typeI_sign` give $J(d,p)=-1$ when $p\equiv1\pmod4$. Hence $d\ge L$ and $2Lua\le2dua=(s+p)/2<p$. The hypothesis on $L$ explicitly requires symbol 1 for every positive integer below it. The bound holds for each witness without assuming Type II failure.

At a prime satisfying `ThirdResidual` and failure of `QuickII`, the [endpoint equivalence](../../ESC/Endpoints.lean) supplies a pair from any solution. Taking $L=11$ preserves that pair and strengthens its product bound. Conversely the two divisibilities and positive $p,u,a$ suffice for a solution. For the universal equivalence, `FourthResidual` supplies `ThirdResidual`. On the same inputs with failed `QuickII` and `Sparse`, [Focus](../../ESC/Focus.lean) and `Pointwise` exchange their conclusions via `Sol p` in both directions. No existence of such inputs is assumed. Proving `Pointwise` remains open.

## Test of the integer constant

At the prime $p=679681\equiv121\pmod{840}$ take $(u,a,s,v)=(1,29978,639351,31869)$. Then $sv=ap+u$, $s+p=4ua\cdot11$ and $ua\nmid169920$. In particular

$$22ua=659516<p<689494=23ua.$$

I checked primality, the Mordell class and these identities in Lean. Separately I enumerated divisors of $x^2$ for $x=(p+t)/4$. Both completion branches fail for $t=3,7,11,15$. At $t=19$ the second Type II row works with $i=5$, $x=169925$, $r=49$. This excludes replacing 22 by 23 for **every individual pair** under the unconditional Mordell hypotheses. It leaves open stronger bounds after Type II failure or after choosing a different witness.
