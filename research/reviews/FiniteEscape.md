# Independent review of finite formula escape

**Pass with the stated prime-values assumption.** I replayed [FiniteEscape.lean](../../ESC/FiniteEscape.lean) at SHA-256 prefix `3d8de80ad97f` on Lean 4.36. The eight public results from `Positive.mul` to `no_norm` had only standard axioms. The [construction](../FiniteEscape.md) at `0ed851717718` is on paper. Lean proves the local obstructions given the hypotheses.

## Checking the specialization

A nonpolynomial rational function has a nonzero proper remainder tending to zero, whereas the polynomial part stays on a fixed rational grid at integers. Finitely many poles and zeros of the remainder can be discarded. The cases $x=0$ and $4x-Z=0$ cannot give a positive completed denominator.

Evaluating at $B=P^2$ after removing exact variable powers is essential. For integral $x(B)$, the denominators of $g(B)$ and $f(B)$ divide both fixed coefficient denominators and powers of $P$, so are 1. Their nonzero constant terms are units at $P$ by construction. Thus $T=f(B)$ is coprime to $P$ even if the full offset is not, and $T\equiv3\pmod4$. With $a=P^j,b=P$, the seed applies to all divisors of $h=g(B)$. For a reciprocal offset the seed instead takes $a=P^{j+1},b=1$. Positivity is multiplicative even for repeated factors. In a completion, $d\mid(px)^2$ and $4x-p\mid d+px$. Both $d$ and $px$ divide $(px)^2$, giving the contradiction at $T$.

In the third row $r=4j-1\equiv4i-1\pmod{4w}$ implies $w\mid j^2$. Hence $J(w,r)=1$ by the power lemma, impossible since $4wP^2\equiv-1\pmod r$. For the two affine orientations use the seed at $h=au$ with $a_{\rm seed}=1$ and $b_{\rm seed}=1$ or $P$. Then $J(au,r)=1$ contradicts $-au\equiv(aP)^2\pmod r$. Stripping one copy of a new prime from a divisor works even when that prime divides the old value. For $d(Z)=A(Z)/b$, multiplication by $b^2$ gives $b^2d(p)\equiv bA(0)\pmod p$. A negative constant is harmless since $p\equiv1\pmod4$. The coprimality clauses in the norm assertion matter.

## Admissibility and content

Use a single primitive factor $F$ for all its occurrences, retaining multiplicities. A factor of $Z$ is handled separately. The polynomial $F(p_*+LRn)/F(B)$ has integral constant term since $p_*\equiv B\pmod L$ and $F(B)\mid L$. Every other coefficient is integral by the factor $L$. This also explains the stronger product $F(B)T\mid L$ when the required congruence is modulo $T$.

For a prime $v\ne P,R$, solve $(p_*-B)/L+Rn\equiv0\pmod v$. This works even at $v\mid L$, and gives $F(p)\equiv F(B)\pmod{vF(B)}$. Thus all quotients are 1 and $p$ is a unit modulo $v$. At $R$ the extra class and exclusions on $R$ give nonzero values. At $P$ the progression traverses all residues, each reduced factor has a nonzero constant term before substitution, and the total degree including $p$ is strictly below $P$. These checks prevent any content prime and any fixed prime divisor of the product. Irreducibility over the rationals survives the affine substitution and scalar division. The extra dual modulus works because $A\mid(R+1)/4$ and $R\mid p+4A^2$.

The claim fixes a finite menu before the prime varies. Schinzel H is needed for general irreducible factors in this proof. Dickson suffices for the linear case. The escape from fixed positive coefficients by square sign does not handle an input-dependent choice of a negative coefficient.

## Numerical check

I reran [finite_escape.py](../../scripts/finite_escape.py) at `2980d4d283d4`. The order certificates check all prime divisors of each group order, with the large factor in $p-1$ certified first. Independently factoring $px$ for each example and enumerating divisors of $(px)^2$ gave 405, 135 and 81 possibilities respectively. None satisfied $4x-p\mid d+px$. At the middle denominator the offset is $3p^2$, so the full offset shares the prime $p$ exactly as claimed. The example checks those three denominators only.
