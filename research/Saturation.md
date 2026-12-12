# Divisor residues and the limit of a density argument

[Lean proofs](../ESC/Saturation.lean) · [Completion](Completion.md) · [Remaining implication](Remaining.md) · [Independent review](reviews/Saturation.md)

**A sufficient condition fails as a universal strategy.** At the residual prime $944329$, there are 64 successful offsets in the full search range $p/4<x<p/2$. None has divisor residues occupying more than half the units, even after restricting to the subgroup they generate. The bound below is formalized. The example is a reproducible finite computation.

## What failure forces

Take $n,t>0$, $n+t=4x$, $b=nx$ and $\gcd(t,b)=1$. Write

$$
S=S_b=\{d\bmod t:d\mid b\},\qquad K=\{k\in(\mathbb Z/t)^\times:kS=S\}.
$$

As $1\in S$, each period $k$ itself lies in $S$. Lean defines `supportPeriods` by filtering $S$ for this equality. The hypotheses allow composite $n$ and $t$. For an odd prime $n=p$ with $p/4<x<p$, coprimality is automatic.

* `atOffset_iff_opposite` gives a completion exactly when $S\cap(-S)\ne\varnothing$. For necessity the [factor-pair criterion](Completion.md) supplies $d\mid b^2$ with $t\mid d+b$. Split $d=uv$ with $u,v\mid b$, write $b=vw$, and cancel $v$ to get $t\mid u+w$. For sufficiency apply [Rav's construction](../ESC/Mordell.lean) to the two divisors.
* `support_bound_of_no_offset` counts the disjoint sets $S,-S$ among the units when completion fails. Hence $2|S|\le\varphi(t)$.
* `support_growth` and `period_bound_of_no_offset` apply to **any** list of $N$ factors outside $K$ whose product divides $b$. Multiplicities count. Under failure,
  $$
  (N+1)|K|\le |S|\le\varphi(t)/2.
  $$

For the lower bound, track $K S_m$ for partial products $m\mid b$. Start at $m=1$ with $|K|$ elements. When $qm\mid b$ and $q\notin K$, choose $d\mid b$ with $qd\bmod t\notin S$. Such a divisor exists because multiplication by $q$ is injective. Write $d=uv$ with $u\mid m$ and $v\mid b/m$. Then $Kqu$ is contained in $K S_{qm}$ and disjoint from $K S_m$. Indeed $kqu=ji$ modulo $t$ with $j,k\in K$ and $i\mid m$ would imply $kqd=jiv\in S$, impossible since $kS=S$. Each step therefore adds at least $|K|$ elements. This argument works directly with the residues and avoids choosing a quotient group.

## Two tests of sharpness

At $(p,x)=(1201,303)$ the support modulo 11 is $\{1,2,3,4,6\}$, disjoint from its negative. At $(1201,304)$ the support modulo 15 is $\{1,2,4,8\}=K$, again disjoint from its negative. At $x=304$ both bounds are equalities with $N=0$. In particular equality at half the units cannot force success.

Both bounds can also be sharp with repeated factors outside a nontrivial stabilizer. At the residual prime $p=66529$, take $t=35$ and $x=16641=3^2\cdot43^2$. Since $43\equiv8$ and $p\equiv8^2\pmod{35}$, we have $S=K\cup3K\cup9K$ with $K=\langle8\rangle=\{1,8,22,29\}$. These three cosets are disjoint, and their union misses its negative. Neither $3$ nor $9$ is a period, as multiplying $9$ by $3$ or $3$ by $9$ gives $27\notin S$. Thus $K$ is the full stabilizer. The list $[3,3]$ gives $(2+1)\cdot4=12=\varphi(35)/2$.

Could a different offset **always** give strict density? One can sharpen the test by taking $J=\langle S\rangle$. If $-1\in J$ and $2|S|>|J|$, a completion follows from the same counting argument inside $J$. The following check rules out even this strategy at $p=944329$. Whenever a completion exists, it verifies $2|S|\le|SS|\le|J|$ by counting just the products of two support elements. Whenever completion fails, the proposed test already fails by its sufficiency.

```python
from sympy import divisors, isprime

p = 944329
assert isprime(p)
hits = []
for t in range(3, p, 4):
    x = (p+t)//4
    S = {r % t for d in divisors(x) for r in (d, p*d)}
    if any(-a % t in S for a in S):
        assert 2*len(S) <= len({a*b % t for a in S for b in S})
        hits.append(t)
assert (len(hits), hits[0]) == (64, 47)
```

The loop covers all 236,082 admissible offsets with $2x<p$. At the first success $x=236094$ and $2+327=7\cdot47$ with $2\mid x$ and $327\mid x$. An independent integer loop using trial division and closing $S$ under multiplication until reaching $2|S|$ also excluded the subgroup test at every offset. The simpler ambient-unit test already fails everywhere at $p=87481$, whose first success has $t=31$ and $1+p\equiv0\pmod{31}$. These examples concern unconditional searches on residual primes. They leave the [conditional Type I implication](Remaining.md) open.

## Sources checked December 12, 2026 UTC

* [Liu Lijia, December 6, Proposition 1 and p. 6 §§4.3–4.4](https://doi.org/10.5281/zenodo.24885066) gives the opposite-residue criterion, binary growth inequality and joint encoding. The formalization uses the full unit count for reduced fractions and a direct coset argument. The paper's later inverse classifications are outside this verification.
* [Hughes, Lean source at 1696f82](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) uses opposite prime-factor residues in a fixed-shift Type II sieve. [Dahan, Theorem 2.10(c)](https://arxiv.org/pdf/2611.08717v1) bounds a sum involving orders in a stabilizer quotient of the divisor-ratio set of $x$ at selected prime shifts. Here $S$ uses divisors of $nx$, retaining both branches for prime $n$.
* [Di Vito, Lean source at 89321c2](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/89321c2fdb7366d00aedf859f7a10a04ab2b51c4/egyptlean/Egyptlean/Basic.lean#L173) has a reduced-fraction necessity proof. [Wang's AI-assisted archive at 48961cb](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/blob/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d/lean4/ErdosStraus/SubgroupChainSaturation.lean#L577) uses subgroup chains and a safe-prime Cauchy–Davenport criterion for Type II. [Pasky's research note at 47629cb](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/z26_kneser_budget.md) discusses the exponent cost of a Kneser argument. These sources were inspected, with no local build of their projects.
* The four local theorem statements checked with Lean against project base `e076f72` depend only on `propext`, `Classical.choice` and `Quot.sound`. No existence result for all primes follows.
