# Sharing two fractions with composite inputs

[Composite.lean](../ESC/Composite.lean) uses the definition of `Lift.Shared q p` in
[Lift.lean](../ESC/Lift.lean). The denominators \(y,z\) stay the same, while
\(x\) at \(q\) becomes \(X\) at \(p\). The tests below use only the input
integers. They require no solution at the smaller input as a premise.

## The source \(3M+1\) is rigid

Take \(M\) even, \(p=4M+1\) prime and \(q=3M+1\).
By `ESC.Composite.rigid`, every such transfer forces \(x=q\) and \(X=pq\).
Indeed the difference of the equations gives
\[
 (pq-4Mx)X=pqx.
\]
Thus \(x\le q\), since \(q<4M\). The factor \(d=pq-4Mx\) divides
\((pq)^2\). If \(p\mid d\), then \(p\mid x\), impossible. Hence
\(dt=q^2\) with \(d\ge q\) and \(t\le q\). Since \(d\equiv q\pmod{4M}\)
and \(q\) is coprime to \(4M\), also \(t\equiv q\pmod{4M}\).
This forces \(t=q\), giving the assertion.

The remaining two terms sum to \(3/q\).
By `ESC.Composite.three_iff`, the transfer works **exactly when some divisor
of \(q\) is 2 modulo 3**. For instance \(p=1201\) has \(q=901=17\cdot53\).
This test is already the first Type I window below. No appeal to minimality
can guarantee the special form of the smaller solution.

## All smaller inputs divisible by four

Fix \(0<4N<p\), with \(p\) prime. Let \(g=p-4N\).
The theorem `ESC.Composite.shared_iff` gives the following finite test for
\(\mathrm{Shared}(4N,p)\).

1. Choose \(h\mid N^2\) with \(g\mid 4h-1\).
2. Set \(e=(4h-1)/g\), \(K=h+Ne=(pe+1)/4\).
3. Find \(a,b\mid K\) with \(e\mid a+b\).

For sufficiency write \(m=(a+b)/e\). Both solutions are explicit,
\[
 x=NK/h,\qquad X=pK,\qquad y=mK/a,\qquad z=mK/b.
\]
Here \(h\mid NK\) follows from \(h\mid N^2\). Both remainders equal
\(e/K\). The construction `ESC.Composite.of_test` only needs positive
\(p,N\) and the displayed arithmetic conditions.

For necessity subtract the equations to obtain
\[
 pNX=gxX+pNx.
\]
If \(p\nmid X\) then \(p\mid x\), say \(x=pu\). But
\((N-gu)X=pNu\) with \(0<N-gu<p\), forcing \(p\mid X\) after all.
Write \(X=pK\) and \(C=gK+N\). Now \(xC=pNK\) and
\(C\mid pN^2\). The key step is to rule out \(p\nmid C\).

Indeed then \(C\mid N^2\), and \(\gcd(g,N)=1\) implies \(C\mid K^2\).
Set \(s=4K-1\). The identity \(p+gs=4C\) gives
\((p/s)=(4C/s)=1\) in Jacobi symbols, since every divisor of \(K\)
has symbol 1 modulo \(s\). This contradicts `Lift.impossible` applied
to \(s y z=pK(y+z)\). Thus \(C=ph\) with \(h\mid N^2\),
\(p\mid s\), and \(e=s/p\) yields the claimed formulas. Finally
\(e/K\) is reduced. The usual two-fraction divisor criterion gives step 3.

## Scope and computations

For \(p=4M+1\), write \(N=M-L\). Then
\[
 g=4L+1,\quad e=4j-1,\quad K=pj-M,\quad h=j+Le.
\]
The pair test is precisely a Type I window. The **extra restriction for
sharing** is \(h\mid (M-L)^2\). In particular \(L=0\) permits \(j\mid M^2\).
At \(p=16267729\), take \(L=0,h=8,e=31,K=126074900\) and
\((a,b)=(389,14)\). The divisor 8 divides \(M^2\) but does not divide \(M\).
See `shared_16267729` and the earlier regression in
[factor_pairs.py](../scripts/factor_pairs.py).

A given successful window need not admit any \(L\). Equivalently one needs
a divisor \(0<h<K\) of \(K^2\) with \(h\equiv K\pmod e\), since
\(K=h+Ne\) and \(\gcd(K,e)=1\). At \(p=37,e=7,K=65\) the pair
\((1,13)\) succeeds, yet the divisors of \(65^2\) below 65 are
\(1,5,13,25\), none congruent to 2 modulo 7.

Among the 11,250 primes below \(10^8\) in the six Mordell classes surviving
the four initial offsets, \(L=0\) missed eight. These all passed for some
\(1\le L\le7\). The table gives the first working positive \(L\) and one
witness. This is a numerical check, with no claim of a uniform bound.

| p | L | h | e | a | b |
|---:|---:|---:|---:|---:|---:|
| 28418329 | 2 | 124 | 55 | 152 | 13 |
| 37467049 | 7 | 1385 | 191 | 190 | 1 |
| 40944649 | 1 | 169 | 135 | 84097 | 8 |
| 50142409 | 2 | 70 | 31 | 26 | 5 |
| 62588089 | 1 | 289 | 231 | 146 | 85 |
| 64214329 | 6 | 119 | 19 | 379 | 1 |
| 68363689 | 2 | 385 | 171 | 335 | 7 |
| 94034329 | 6 | 1944 | 311 | 1282 | 895 |

Reproduce in Python with SymPy and `PYTHONPATH=scripts`.

```python
from probe import early, primes_below
from factor_pairs import offset
from sympy import divisors

def hit(p, L):
    N = p // 4 - L
    for h in divisors(N*N):
        e, r = divmod(4*h - 1, 4*L + 1)
        if r:
            continue
        residues = {a % e for a in divisors(h + N*e)}
        if any(-a % e in residues for a in residues):
            return True
    return False

count = 0
for p in primes_below(10**8):
    if early(p) or offset(p, 4):
        continue
    count += 1
    if not hit(p, 0):
        print(p, next((L for L in range(1, 8) if hit(p, L)), None))
print(count)
```

## Related sources checked

I searched arXiv, OpenAlex and GitHub for composite-input methods,
Lean developments and notebooks. Relevant comparisons are
[Dahan's two linear forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex#L471-L555),
[Hughes's Lean shift branches](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean#L401-L535),
[scaling from a divisor in p4rakernel](https://github.com/umpolungfish/p4rakernel/commit/33fb1416194e93fe67b464fdcd59e1f9cfb7eca6)
and [Tne-max's offset notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb).
The question here is which decompositions preserve two terms across inputs.
I did not find this exact restriction in the sources examined.

## A prime requiring \(L=98\)

The previous bound of seven in the finite sample fails at
\(p=171292489\), a prime congruent to 529 modulo 840 that survives the
four offsets. With \(M=42823122\), the first transfer occurs at
\[
 L=98,\quad h=107584,\quad e=1095,\quad K=46891318864,
 \qquad (a,b)=(887,208).
\]
For \(0\le L\le98\), the divisibility in step 1 leaves 282 candidate
pairs \((L,h)\). Only this one passes step 3. Checking all divisors of
\(K^2\) instead gives the same result, with 1,778,526 divisors counted
across the 282 lists. In this check a pair exists precisely when
\(d\equiv-K\pmod e\) for some \(d\mid K^2\). Indeed split \(d=uv\)
with \(u,v\mid K\) and cancel \(v\) to obtain the pair \((u,K/v)\).
The converse uses \(d=aK/b\).

The first successful unrestricted Type I window here is \(e=19\),
\(K=813639323=7\cdot59\cdot1970071\), using the pair \((1970071,1)\).
No divisor of \(K^2\) below \(K\) is congruent to \(K\) modulo 19, so
that window cannot transfer for **any** \(L\). The first successful
window allowing a transfer is \(e=31\) with \(L=20132\). Thus minimizing
\(e\) and minimizing \(L\) give different answers. Whether some window
always transfers at a prime having a Type I solution remains open.

The following Python reproduces the finite claims with `PYTHONPATH=scripts`.

```python
from sympy import divisors, factorint, isprime
from probe import early
from factor_pairs import offset

p = 171292489
M = p//4
assert isprime(p) and p % 840 == 529 and not early(p) and not offset(p, 4)

def square_divisors(K):
    ds = [1]
    for q, k in factorint(K).items():
        ds = [d*q**i for d in ds for i in range(2*k+1)]
    return ds

count = total = 0
for L in range(99):
    N = M-L
    for h in divisors(N*N):
        e, rem = divmod(4*h-1, 4*L+1)
        if rem:
            continue
        K = h+N*e
        ds = square_divisors(K)
        count += 1
        total += len(ds)
        if any((d+K) % e == 0 for d in ds):
            print(L, h, e, K)
print(count, total)
for e in range(3, 32, 4):
    K = (p*e+1)//4
    ds = square_divisors(K)
    if any((d+K) % e == 0 for d in ds):
        print(e, [M-(K-h)//e for h in ds if h < K and (K-h) % e == 0])
```
