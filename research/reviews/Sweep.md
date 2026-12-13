# Independent review of the five large-prime tests

December 12, 2026 in Chicago. [Script](../../scripts/large_g.py) SHA-256 prefix `5cdfeeb315c3`, [note](../Sweep.md) `caea8a23ebaf`. **Passed for the stated sample and local assertion.** The experiments are outside Lean.

## Independent enumeration

I reran the default command and separately used SymPy's sieve, factorization and Jacobi symbol. I imposed both initial tests at all four offsets, including 15. For the reciprocal test I formed the products of two divisors of $K$ and checked $4D+1\equiv0\pmod t$. Instead of specializing the five targets, I enumerated $k\mid6$, $a\mid k$, $e\mid a+kq/a$ with $4k\mid e+1$, then tested **both** $p+e$ and $pe+1$ for divisibility by $q$. Every matching entry had $e=t$ and $a>1$. I tested the dual condition directly for every $q\equiv3\pmod4$ in the large-prime list, bypassing the size cutoff.

All ten rows of the occurrence, offset and input table agreed. Among 1,732 inputs there were 44,357 retained rows, 6,191 hits by the divisor product test, 3,510 hits with an eligible negative prime, and 547 rows with at least one match. The five match counts in the note's order were 245, 106, 113, 78 and 42. The two direct dual hits both used $r=98$. Among the 1,253 inputs without matches, 675 first passed only the fixed test, 37 only the dual test and 541 both. The first index was 5 for 565 and 6 for 441. The largest first index was 27 for $p=8803369$, with fixed witness 121. These results concern the chosen window only.

## Local implication and a negative control

The maximum absolute cross-difference of the five fractional targets is 16, attained between $2/3$ and $6$. An eligible denominator divides $k$ and is coprime to $t$. The character argument uses the Jacobi symbol and is valid for composite $t$. In the small-seed enumeration the unique tuple gives $s t-1=1456=4\cdot91\cdot2^2$, and $k=6$ is impossible because $24\nmid32$. Thus $p\equiv5\pmod{13}$ and $p\equiv1\pmod3$, enough for the dual at index 10. The bound follows from $31p+1=728q$ and $q>186$.

The seed-23 example first passes at index 6 with fixed witness 68924 as reported. This particular rescue is not forced by its local data. Keep $\ell=23,t=55,s=87,k=a=2,d=299$ and use
$$p=359778241,\qquad q=8272493.$$
Both primes satisfy the same marked conditions, now with $p\equiv361\pmod{840}$. Neither test hits at index 6 or 10. The first hit occurs at index 8 with fixed witness 196.

~~~python
from sympy import divisors, isprime, legendre_symbol
p, q = 359778241, 8272493
assert isprime(p) and isprime(q) and p % 840 == 361
assert next(r for r in range(2,24) if legendre_symbol(r,p) == -1) == 23
assert p*55+1 == 4*2*q*299 and q % 55 == 53 and 44*q*q < p*p
assert 87*55 == 4*299*4+1 and all((d+1)%55 for d in divisors(598*q))
for h in [*range(1,9),10]:
    z, x = 4*h-1, p//4+h
    assert all((p+4*r)%z for r in divisors(h*h))
    F = [r for r in divisors(x*x) if (x+r)%z == 0]
    assert (min(F) if F else 0) == (196 if h == 8 else 0)
    if h <= 4:
        assert all((4*r+1)%z for r in divisors(x*x))
~~~

## Source scope

I checked the pinned Adeel-19U general theorem, positive-shift obstruction and Z-list preamble. The latter checks concern positive $\tau$ and $\tau^{-1}$. They give no exclusion at $-t^{-1}$ merely from the size of $q$. I also checked the six family 381 manuscript passages against the [Lean scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/381.md). The monopole statement uses spins of $L(n,1)$ for positive odd $n$. The Lean endpoint invokes the exotic-sphere existence result directly. No external library was rebuilt. The comparison-count analogy supplies no number-theoretic hypothesis or estimate.
