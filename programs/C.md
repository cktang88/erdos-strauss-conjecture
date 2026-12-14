# Program C · Search for a guarantee

[Program](../PROGRAM.md#c-search-for-a-guarantee) · Accepts only gate types G and X.

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| C1 | Exact positivity: compute the numbers of Type I and Type II solutions for every residual prime below $10^6$. Test them for exact relations with $h(-kp)$, $h(-4kp)$ for small $k$ and with representation numbers of small binary and ternary forms. After [B2](B.md#december-14-2026--b2-first-milestone), include non-square composites: coprime counts are positive at every non-square tested and vanish at every odd square by Elsholtz–Tao Prop. 1.6, so a candidate must behave the same way. Dirichlet's class number formula gives that kind of positivity for $L(1,\chi)$ with $\chi$ nonprincipal | Open | No exact relation among the natural candidates |
| C2 | Primality structure: after B2, list the structures available only for primes (splitting in $\mathbb Q(\zeta_{24})$, Gauss and Jacobi sums, factorization in $\mathbb Z[\zeta_{24}]$). For each, state whether it yields a fully factored integer with a divisor in the exact class required by (D) | **Killed December 14** by [B2](B.md#december-14-2026--b2-first-milestone): below $10^7$ every non-square composite has a coprime Type I or II hit | B2 shows composites behave like primes, or every candidate only gives signs |
| C3 | Forms correspondence: find a correspondence in which the congruence $x\equiv z-1\pmod{2z}$ of the [forms picture](#december-14-2026--c3-set-up) becomes an inequality, so that reduction theory or a pigeonhole argument forces a solution at every prime. Paper mathematics, no tables. Long shot | Open | Every candidate correspondence still leaves a congruence whose modulus depends on the solution (type D) |

## Log

Append one entry per round: date, milestone, gate sentence, gate type, outcome, reviewer.

### December 14, 2026 · C3 set-up

*Gate:* if a correspondence turns the congruence into an inequality, nothing is left, since every class of forms has a reduced representative. Type G.

**The forms picture (paper, elementary).** The first QuickII test with $r=a^2$ asks for $t\mid p+4a^2$ with $t\equiv-1\pmod{4a}$; then $a\mid i=(t+1)/4$ and $4/p=1/(pi)+1/y_1+1/z_1$ with $y_1=(pi+a^2)/t$, $z_1=(pi+p^2i^2/a^2)/t$. Write $p+4a^2=XY$ with $X=t$ and put $z=2a$, $x=X-z$, $y=Y-z$. Then
$$p=xy+yz+zx,\qquad z\text{ even},\qquad x\equiv z-1\pmod{2z}.$$
Conversely every such representation with $x,y\ge1$ gives a hit. The hits with $Y\le2a$ have $y<0$ and are not covered. With $(A,B,C)=(x+z,z,y+z)$, representations as $xy+yz+zx$ are binary quadratic forms $Au^2+2Buv+Cv^2$ with $AC-B^2=p$. This is the classical route to counting representations as $xy+yz+zx$, whose number is governed by class numbers of discriminant $-4p$, of size about $\sqrt p$.

*Computation:* [xy_forms.py](../scripts/xy_forms.py) enumerates all such representations for $p\equiv1\bmod4$ below 20,000 and converts each to an exact triple: 7,131 representations, all exact.

**Where it stops.** Reduction theory gives inequalities such as $|2B|\le A\le C$, and genus theory and level structure handle congruences with a **fixed** modulus. Those give the Mordell residue classes and the [sign lemma](../research/HardPrimes.md). The required congruence has modulus $2z$, which depends on the solution itself. This is (D) in its sharpest form. Only a polylogarithmic share of the roughly class-number many representations satisfies it, consistent with fact 3. A guarantee needs a different correspondence in which this condition becomes an inequality, as in the proofs of Fermat's two-square theorem and of the results on $xy+yz+zx$. Whether one exists is unknown.

*Novelty:* not checked. *Reviewer:* not yet reviewed; the algebra is checked exactly by the script.
