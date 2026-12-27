# December 27 · independent review of the family 387 gate decision

[Literature section under review](../Literature.md#december-27--family-387-leading-coefficients-artin-holomorphy-and-synthetic-cohomology) · [Dead ends](../DeadEnds.md) · [Pinned source](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)

December 27, 2026. Independent agent, asked to refute the rejection of OpenAI family 387 at the gate. No repository files were edited by the reviewer. Nothing from the OpenAI repository was built or run; the eight manuscripts were converted to text and searched, and the Artin twists paper was read at §1.4 and §§11–12.

**Verdict.** The rejection stands. Five corrections and one missing row, all applied.

## Confirmed

* Eight manuscripts; titles, links and anchors correct at commit `0364b3e`. The December 20 section does not use Proposition 18.3.
* None of the eight manuscripts mentions Erdős–Straus, unit fractions or Egyptian fractions. Theorem 23.6 of the strong BSD paper is the congruent number pair $n=34$ and its twist by 137, $n=4658$.
* The character formula for divisors $d\equiv-1\pmod K$ of $N=4wh^2p+1$, $K=4wh$. Here $N\equiv1\pmod K$.
* The Type II parametrization: $(4whu-1)(4whv-1)=4wh^2p+1$ is equivalent to $4/p=1/(wuv)+1/(whvp)+1/(whup)$. All 7,528 solutions with $p\nmid x$ and $p\mid y,z$ for primes below 3000 have this form. The second QuickII test at index $i$ is the slice $(u+v)/h=4i-1$ with $x=M+i$; the first is the slice $whv=i$.
* The rank-one bound $R=L'\,\#\mathrm{tors}^2/(\Omega\,\#Ш\prod c)\le L'\,\#\mathrm{tors}^2/(\Omega\prod c)$.
* Tunnell's ternary forms have level 128.
* The substitution $x=zw-1$ gives $p=y(z(w+1)-1)+z(zw-1)$.

## Corrections (applied)

1. The Diophantine applications are not only congruent number curves. The Artin twists paper has a trace torsor over $P=(13,33)$ with points everywhere locally and no rational point, equations for all 80 classes of $Ш(A/\mathbb Q)\cong(\mathbb Z/2)^4\oplus\mathbb Z/5$, the contact formula (Theorem 12.3) computing a Brauer–Manin obstruction as $-\chi(a)$ for a power-residue character, and Theorem 12.7.
2. The substitution does not remove the modulus: it gives $(z(w+1)-1)(y+z)=p+z^2$, a divisor of $p+z^2$ congruent to $-1$ modulo $2z$, which is (D) verbatim.
3. Row 3 named the wrong objects. The second test needs a divisor $r$ of $x^2$, $x=(p+\ell)/4$, with $r\equiv-x\pmod\ell$; the first needs a divisor $r$ of $i^2$, $i=(\ell+1)/4$, with $4r\equiv-p\pmod\ell$.
4. Two summaries were wider than the papers: Ш realization is of the $p$-primary part $Ш(Z/\mathbb Q)[p^\infty]$; twist nonvanishing is for finitely many fixed varieties, $\ell$ large, characters of $\ell$-power order and conductor $q$, and a positive density of primes $q\equiv1\bmod\ell$.
5. "Not small sections" overclaimed: in synthetic cohomology I, $H^0$ consists of synthetic sections with pole bounds. The correct statement is that it supplies no lattice in which the class $-1\pmod{2z}$ becomes a size condition.

Missing row: the contact formula and Cassels–Tate pairing give power-residue information on fixed quantities and forbid points rather than force them; with $\operatorname{Br}U_n/\operatorname{Br}\mathbb Q\cong\mathbb Z/2$ (Bright–Loughran) no cyclic algebra of order greater than 2 lives on the surface. Type S.

Minor: name the Elsholtz–Tao Type II parametrization in row 1 and note that Tunnell decides existence by vanishing; require a generic plane in row 2; note that family 384 already gives effective Chebotarev; classify Kato's main conjecture as D, not A; word the Proposition 18.3 fix as a correction to the proof; state which applications sections were read.

## Attempts to pass the gate (all fail)

* **X via Waldspurger.** For fixed $K$ the count is a coefficient of a weight-one Eisenstein series, not a cusp form. Total counts are polylogarithmic (fact 3), while weight-3/2 cusp coefficients at primes are of size about $p^{1/4}$; in Tunnell's criterion existence corresponds to vanishing. Type D.
* **G via root number $-1$ on a family $E_p$.** Rational points carry no information here (December 20, row 1). Descent images are squarefree divisors with Hilbert-symbol conditions. Type S, R.
* **G via the contact formula as a reciprocity for the exact class.** It evaluates a character on a known coefficient; (D) needs the class of an unknown divisor. Type S.
* **G via effective Mordell–Weil** (synthetic cohomology II certificates and the regulator bound). Decides one curve, which fact 2 already does. Type U, D.
