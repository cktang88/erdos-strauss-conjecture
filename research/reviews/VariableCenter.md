# Review of shared prime indices

**Pass.** I replayed [the module](../../ESC/VariableCenter.lean) at SHA-256 prefix `c9e6b78e95b1` and checked [the note](../VariableCenter.md) at `795c5a8fb4f4`. The public theorems `obstruction`, `reciprocal` and `direct` use only `propext`, `Classical.choice` and `Quot.sound`. Neither the finite example nor the argument assuming Dickson's conjecture is needed in Lean.

## Divisor reductions

Even if $R\mid tU+v$, a divisor of $R(tU+v)$ splits as $m$ or $Rm$ for $m\mid tU+v$. It is unnecessary to allocate disjoint factors to the two divisors. After ordering, the three positive multiples of $t$ are $am+bn$, $av+bnA$ and $avB+bvA$. The last follows by multiplying the middle one by $B$ and using $nB=tU+v$. Thus $m$ and $B$ are both large enough to bound their complementary factors $A$ and $n$. No cancellation of $v$ modulo $t$ occurs, which is important in the direct row. Clearing $k$ there need only preserve divisibility in one direction.

For the actual prime input the direct obstruction can also be seen without complementary factors. Every divisor of $pR(c+k)$ is $p^i R^j e$, $i,j\in\{0,1\}$, $e\mid c+k$. Since $kp=ct+c+k$ and $4kR=t+1$, multiplying this divisor by $4k^2$ gives the residue
$$
e\, k^{1-i}(c+k)^i(4k)^{1-j}\pmod t.
$$
These are fixed positive integers at fixed $c,k$, so no pair is opposite for sufficiently large $R$. The same reasoning would fail for the unprescribed divisors of $tc+k$ in the reciprocal row. The checked proof handles both rows even for composite $p$.

## Finite and conditional checks

Independent integer trial division confirms $R_0,p_0$ prime and $p_0\equiv529\bmod840$. I tested every ordered divisor pair of each full row, including repeated divisors. In the index order $1,2,3,6,R_0,2R_0,\ldots,6R_0$ the numbers of distinct residues in the two rows (direct first) were
$$
(1,1),(3,3),(5,5),(11,11),(6,6),(9,19),(8,12),(14,14),(8,24),(15,37).
$$
All twenty tests miss. Meanwhile $p_0+16=95\cdot3127$, $4\mid24^2$ and $3\cdot24^2\le6R_0$, so the input is solvable.

I recomputed the eight quotients and their primality. The product modulus is $D=2^{16}3^5 5^3 7^2\cdot11\cdot19\cdot23\cdot103$. Every constant-slope pair is coprime, and the ten rational roots are distinct. For primes dividing $D$ below 103 the constants are nonzero. At 103 the values for $s=1$ in the order $R,p$, followed by the four table rows read left to right, reduce to $17,100,97,101,13,76,7,60,3,36$. Any prime outside this list exceeds ten and has at most ten forbidden classes. The progression keeps $95\mid p+16$, and $4h-1\mid D/g$ for all eight entries. The absence of opposite residues therefore persists under the simultaneous primality assumption. The one finite failure already refutes the assertion that this choice of indices works at every prime. Neither argument addresses a hypothetical global failure of QuickII.

I refreshed [the fixed-shift Lean source](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean), [Pasky's inverse experiment](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/Z62_INVERSE.md), arXiv and GitHub Lean and notebook searches. No external result entered the checks above.
