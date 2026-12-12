# When can a Type I window share two terms?

Use a prime \(p=4M+1\), a positive \(e\equiv3\pmod4\) and
\(K=(pe+1)/4\). An [E-window](Windows.md) succeeds if there are opposite
divisors of \(K\) modulo \(e\). In this note a transfer uses some smaller
input \(4N\) and the changed denominator \(pK\) at \(p\), as in
[Composite](Composite.md). The arguments here are written deductions.

## Two signs and a bound

At a **successful** window, a transfer exists exactly when two distinct
divisors of \(K\) have the **same** residue modulo \(e\). Indeed the
additional condition is \(0<h<K\), \(h\mid K^2\), \(h\equiv K\pmod e\).
Split \(h=u(K/v)\) with \(u,v\mid K\) using the two copies of \(K\).
Then \(u<v\), and cancellation is valid since \(\gcd(e,K)=1\).
Conversely a collision gives \(h=uK/v\) and
\(N=((v-u)/e)(K/v)\). The equality \(K=h+Ne\) implies
\(p-4N=(4h-1)/e>0\) and \(h\mid N^2\).

Let \(A\) count unordered opposite pairs of positive divisors. Equivalently
\[
 A=\sum_{a<b,\ (a,b)=1,\ ab\mid K,\ e\mid a+b}\tau(K/(ab)).
\]
Dividing each pair by its gcd gives this formula, since the possible common
multipliers are precisely the divisors of \(K/(ab)\).

**Necessary conditions for a successful window to lack a transfer.** If
\(e<p-2\), both inequalities must hold,
\[
 2A\le\tau(K),\qquad
 2(\tau(K)-A)\le\varphi(e)-2^{\omega(e)}.
\]
To prove this, suppose the divisor residues \(D\) are all distinct.
Negation pairs up the \(2A\) elements of \(D\cap(-D)\), giving the
first inequality. The union has size \(2\tau(K)-2A\).
It avoids every root of \(4x^2\equiv1\pmod e\). Indeed a divisor \(d\)
at such a root would have the same residue as \(K/d\). Equality of
these divisors would give \(K=d^2\) and \(pe=(2d-1)(2d+1)\), forcing
\(2d+1\ge p\) and \(e\ge p-2\). The root set is closed under negation
and has size \(2^{\omega(e)}\) by the Chinese remainder theorem on the
odd prime powers. This proves the second inequality.

In particular \(\tau(K)>\varphi(e)-2^{\omega(e)}\) suffices for a
transfer given success. The bound with \(A\) can be stronger. At
\(p=2521,e=27,K=17017=7\cdot11\cdot13\cdot17\), both sides of the
divisor-count threshold equal 16. The only opposite pairs are
\((17,91),(187,1001)\), so the second inequality would demand
\(28\le16\). The collision \(11\equiv119\pmod{27}\) gives \(N=572\).

## Local tests do not force collisions

The prime \(p=944329\) survives the four offsets. It satisfies
[the two sparsity bounds](Pointwise.md) at all 236,082 candidate offsets.
Two windows are as follows, with \(K=abd\), \(a+b=eu\),
\(se=4a^2d+1\) and \(s+p=4uad\).

| e | K | a | b | u | d | s | Distinct residues = divisors |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 155 | 36592749 | 27 | 283 | 2 | 4789 | 90095 | 16 |
| 179 | 42258723 | 113 | 1677 | 10 | 223 | 63631 | 32 |

Each has just the two opposite pairs \((a,b),(da,db)\), giving one
coprime pair. Both satisfy the [short-pair](Pointwise.md) conditions
and have prime nonresidue \(d\). The second even has prime \(e\) and
squarefree \(K\). Neither permits a Type II exchange at the same
\((u,a)\), a dual hit at modulus \(e\), or a fixed Type II hit at offset
\(s\). Both have injective divisor residues, so neither can transfer.
The prime has a Type II hit at index 12. These examples leave open
what follows from **global** Type II failure and whether a different
successful window must always transfer.

Run `python3 scripts/rotation.py` to check sparsity. The following Python
uses SymPy with `PYTHONPATH=scripts`.

```python
from math import gcd
from sympy import divisors, isprime
from probe import early, first_ii
from factor_pairs import offset

p = 944329
assert isprime(p) and not early(p) and not offset(p, 4) and first_ii(p) == 12
for e, a, b, u, d, s, n in [
    (155, 27, 283, 2, 4789, 90095, 16),
    (179, 113, 1677, 10, 223, 63631, 32)]:
    K = a*b*d
    assert 4*K == p*e+1 and a+b == e*u and s*e == 4*a*a*d+1
    assert s+p == 4*u*a*d and a*p+u == s*b and 19 <= s < p
    assert gcd(u,a) == 1 and 22*u*a < p and (p//4) % (u*a)
    assert isprime(d) and pow(d,p//2,p) == p-1
    ds = divisors(K)
    assert len(ds) == len({z % e for z in ds}) == n
    assert {(z,w) for z in ds for w in ds if z<w and (z+w)%e == 0} == {
        (a,b), (d*a,d*b)}
    assert all((z+1) % (4*u*a) for z in divisors(s*b))
    assert all((p+4*r) % e for r in divisors(((e+1)//4)**2))
    x = (s+p)//4
    assert all((x+r) % s for r in divisors(x*x))
```

## Related searches

I checked arXiv, OpenAlex and GitHub on December 12, 2026 UTC.
The comparisons included [divisor ratios and shifts](https://doi.org/10.5281/zenodo.23760688),
[Dahan's divisor forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex#L471-L555),
[Hughes's Lean shift branches](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean#L401-L535)
and [the finite offset notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb).
No external existence claim is used.
