# Internal review of the López comparison

**December 12, 2026 UTC.** I found no mathematical gap in [ClaimTest.lean](../../ESC/ClaimTest.lean) or the deductions in [ClaimsUpdate](../ClaimsUpdate.md). The results relate two congruences to the Type II search, disprove a proposed bound on the López product and give an interval construction. Universal coverage remains open.

I read [López v3, pp. 8–9 and 17–18](https://arxiv.org/pdf/2404.01508v3), the latest version returned by arXiv, and the [September audit at revision 99267a4](https://github.com/chokmah-me/fragile-proof-audit/blob/99267a4acb72d89718fffeb6246dc2e3f708f036/docs/audits/erdos-straus-gate.md). I reran Lean 4.36.0 on the local module with SHA-256 `2ab17eb8207fb477d0febb6836bdba27359cc420ea4168b08667f13f3e75d9b7`, appending axiom queries for `lopez_iff_comparable`, `Lopez.quickII`, `lopez_of_pair`, `lopez_factorial_interval` and `lopez_cutoff_2521`. All five used only `propext`, `Classical.choice` and `Quot.sound`.

## Quantifiers and cancellation

* In Conjecture 1, $d,n$ are positive, so $i=dn>0$ and $4i-1$ is a genuine modulus. Taking $r=d$ or $r=in$ gives $r\mid i^2$ with complementary factor $dn^2$ or $d$. In the second case $4in-n=(4i-1)n$.
* In reverse, $r\mid i^2$ forces $r>0$. If $r\mid i$, set $n=i/r,d=r$. If $i\mid r$, write $r=in$. Cancelling $i$ in $in\mid i^2$ gives $n\mid i$ and $d=i/n$. This avoids the distinct divisibility hypotheses in the statement and proof of López's Theorem 6.
* In [Transfer.lean](../../ESC/Transfer.lean), `dual_to_fixed` accepts an arbitrary positive dual index and returns a fixed index $1\le j\le M$. This is the bound needed by `fixed_iff_shortII`. Primality and $3\mid M$ permit `residual_shortII_iff` to give the shared cutoff. The transfer makes no promise to preserve comparability at a short index. No converse from `QuickII` to `Lopez` is used.

## A direct exhaustive check

Write $p$ for one of the 273 primes below $10^5$ in the six classes. For the first congruence and $n=1$, $4d-1\mid p+1$ implies $4d\le p+2$. For $n\ge2$, $4d(n-1)\le p+1$ and hence $2dn\le p+1$. The second congruence gives $3dn\le(4d-1)n\le p+1$. Thus $dn\le (p+1)/2$ suffices for this independent test.

I enumerated the actual congruences by arithmetic progression, without using the published checker's transformation. The first family misses 2521 and 66529. The second misses 5569, 9601 and 83449. All 273 are covered. The following reproduces that finite test.

```python
from sympy import primerange, divisors
P = [p for p in primerange(100000) if p % 840 in (1,121,169,289,361,529)]
A, B = {}, {}
limit = (max(P) + 1) // 2
for d in range(1, limit + 1):
    for n in range(1, limit // d + 1):
        m = 4*d*n - 1
        for hits, v in [(A, 4*d), (B, n)]:
            for p in range(-v % m, 100000, m):
                if p not in hits or d*n < hits[p][0]:
                    hits[p] = d*n, d, n
assert len(P) == 273
assert [p for p in P if p not in A] == [2521, 66529]
assert [p for p in P if p not in B] == [5569, 9601, 83449]
assert B[2521] == (22, 11, 2)
assert [(i,r) for i in range(1,15) for r in divisors(i*i)
        if (2521+4*r) % (4*i-1) == 0] == [(12,16)]
```

The noncomparable pair is the only dual hit through 14. Separately, at each $t=3,7,11,15,19$ I checked that no divisor of $(2521x)^2$ is congruent to $-2521x\pmod t$, where $x=(2521+t)/4$. Thus 2521 survives even the first five offsets.

## The interval

López's fixed pair $N,N-1$ fails at $N=6,j=2$. The varying pair works for **every** $1\le j\le\lfloor N/2\rfloor$. Let $x=N!$, $p=4(x-j)+1$, $a=2j$, $b=2j-1$. Then $x=wab$ since $a,b$ are coprime divisors of $x$. The equation $p+a=(4wa-1)b$ is exactly the second congruence. It also gives an elementary check on the intended solution. Taking denominators $x,px/a,px/b$ gives sum $(p+a+b)/(px)=4/p$. I checked the cleared equation and congruence for all such $j$ at $2\le N\le119$, including the endpoint $N=2$. The Lean interval theorem establishes the López assertion for $4M+1$ throughout this range of $M$ for arbitrary $N$. Theorem 10's full chain also uses the familiar formulas for even inputs and inputs congruent to 3 modulo 4.

## Scope of the source update

I checked the linked source statements, with no attempt to recompile the external projects. [Issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5573578077) closes on inclusion of the target. The current Suro-One file still declares `good_divisor_exists`. [Balaji's December 6 Lemma 3](https://doi.org/10.5281/zenodo.24889961) still infers admissibility for an individual input from an infinite supply of keys. [Bebeshin's Theorem 1](https://doi.org/10.5281/zenodo.24618672) orders specific shifts $s$ and tests two prescribed denominators per shift. It supplies no exclusion of a specified common coefficient $d$ over all shifts.

The linked Adeel statement excludes unit squares. Hughes's [upper bound](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/RankinAndMain.lean#L968) has a constant depending on the fixed set, and the lower bound takes two hypotheses. The [commit](https://github.com/mathdiscoveries/erdos-straus-type-ii/commit/1696f8277cde3ab04e413e061ccad378e2d65984) is dated December 9 UTC. GitHub's repository push timestamp was December 11. The Kaggle loop is finite, and the Colab companion samples at most the last 100 records. The linked Lean goal `one_mod_840` indeed includes $n=1$, impossible for its positive triples. These checks do not certify the numerical output of either notebook.
