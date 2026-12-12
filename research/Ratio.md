# Which prime factors support a divisor ratio?

[Block criterion](Coupled.md) · [Simultaneous supply](GlobalII.md) · [A miss at 12721](Supply.md) · [Fixed denominators](../ESC/Completion.lean)

Let $p\equiv1\pmod4$ be prime. At $p/4<x<p/2$ write $t=4x-p$, $b=px$. For a prime $q\mid x$ ask whether
$$
-q\in R_t(b/q),\qquad R_t(c)=\{u/v\bmod t:u,v\mid c\}.
$$
Call this a hit for $q$. All ratios are units since $\gcd(t,b)=1$. The exact results below are proofs on paper. Allowing **either sign** of the quadratic character gives an equivalent formulation of solvability. The narrower search below uses only specific negative primes and has been checked over a finite range.

## Fixed prime and fixed denominator

**Criterion.** A hit for $q$ is equivalent to a completion
$$
4/p=1/x+1/y+1/w
\qquad\text{with}\qquad
q^2\mid x\quad\text{or}\quad q\nmid\gcd(y,w).
$$

Indeed $R_t(c)=\{D/c\bmod t:D\mid c^2\}$. The forward inclusion follows from $D=u(c/v)$, and the reverse from splitting the prime exponents of $D$ over two copies of $c$. Hence the target asks for $D\mid(b/q)^2$ with $D\equiv-b\pmod t$. Then $E=b^2/D$ satisfies $E\equiv-b\pmod t$. This gives $ty=D+b$, $tw=E+b$ and the desired equation. Conversely each completion gives positive integers $D=ty-b$, $E=tw-b$ with $DE=b^2$ and these two residues.

This completion gives a hit precisely when one of $D,E$ divides $(b/q)^2$, allowing interchange of $y,w$. Write $e=v_q(x)=v_q(b)$. Failure for this completion requires both valuations to exceed $2e-2$ and sum to $2e$. This is equivalent to $e=1$ and both valuations being 1. At $e=1$ that is equivalent to $q$ dividing both $y$ and $w$, proving the criterion.

## Choosing the prime freely

**Existence lemma.** There is a solution at $p$ if and only if there is a hit for some prime $q\mid x$ at some $p/4<x<p/2$.

One direction follows from the criterion. For the other, choose a completed $x$ in this range by [the smallest denominator bound](../ESC/Completion.lean). Suppose every prime factor of $x$ fails. Then $x$ is squarefree and divides both $y,w$. Hence $(D/x)(E/x)=p^2$. The pair $(p,p)$ is impossible since it would give $D=b$ and $t\mid 2b$, whereas $t\ge3$ is coprime to $2b$. So one of $D,E$ equals $x$, forcing $t\mid p+1$.

In this remaining case put
$$
A=(p+1)/t,\quad h=(t+1)/4,\quad x'=Ah,\quad t'=4x'-p=A+1.
$$
Here $t\equiv3\pmod4$, $A\equiv2\pmod4$ and $0<t'\le(p+1)/3+1<p$. Thus $x'$ is in range. Every prime $q\mid A$ works at $x'$ since
$$
-q\equiv 1/(A/q)\pmod{t'},\qquad A/q\mid px'/q.
$$
Some such $q$ even has $J(q,t')=-1$ since $J(A,t')=J(-1,t')=-1$.

The change of denominator can be necessary. At $p=4729$, $x=1193$ is prime and $t=43\mid p+1$. The choice $D=x$ completes $x$, but $-x\equiv11\pmod{43}$ misses $R_t(p)=\{1,-1\}$. Here $A=110$ gives $x'=1210$ and $q=11$ works.

**When a negative prime is guaranteed.** For $q\mid x$ one has $J(q,t)=J(q,p)$ by reciprocity and $p\equiv-t\pmod q$. For $q=2$ use $p\equiv-t\pmod8$. If a completion has $J(p,t)=1$ or is Type II, some negative prime $q\mid x$ works at that same $x$. Indeed $D/b\equiv-1\pmod t$ has Jacobi symbol $-1$. Thus some prime factor of $b$ with negative character has odd exponent difference $v_q(D)-v_q(b)$. The prime $p$ cannot account for it in either case. In Type II both $y,w$ are divisible by $p$, so $v_p(D)=v_p(E)=1$. For the resulting $q\mid x$, one of $v_q(D),v_q(E)$ is at most $e-1\le2e-2$, giving a hit.

At $p=3361$, $x=990$ has the completion $(990,5555,336066390)$ with all denominators divisible by 11. Its only negative prime factor is 11 and no hit for 11 occurs anywhere in the stated range. The positive prime 3 works at $990$ since $3^2\mid990$. The existence lemma therefore leaves open the search restricted to negative primes across all $x$.

## The starting nonresidue and the supplied primes

For each of the six residual classes modulo 840, choose $d$ the least positive nonresidue and $L$ the second prime nonresidue. The first nonresidue is prime by multiplicativity. Test $q=d$, then all negative primes dividing $p+4di^2$ for $0<2i<L$. In each test vary $x$ over **all** multiples of $q$ in the stated range. At $p=12721$ the starting prime 13 works at $x=3185$ since $49+13\cdot5=114$ is divisible by $t=19$ and both 49 and 5 divide $3185/13$. [None of the supplied primes works there at any denominator](Supply.md).

Among all 20,513 residual primes below $10^7$, the following eight miss for $d$. For each, the table gives a supplied prime and a denominator where it works. This checks a restricted family only up to the stated bound.

| $p$ | $d$ | $L$ | $q$ | $x$ |
|---:|---:|---:|---:|---:|
| 3361 | 11 | 13 | 17 | 850 |
| 5881 | 11 | 13 | 13 | 1482 |
| 21841 | 11 | 19 | 19 | 5472 |
| 51769 | 19 | 23 | 41 | 12956 |
| 59929 | 19 | 23 | 31 | 15066 |
| 67369 | 19 | 29 | 41 | 16851 |
| 210961 | 23 | 29 | 97 | 52768 |
| 1083289 | 41 | 43 | 97 | 270824 |

### Reproduction

This standard-library Python check forms the residues of divisors of $px/q$ by taking the divisors of $x/q$ and their products with $p$. It stops at the first successful denominator for each prime tested.

```python
from math import isqrt

def factors(n):
    out = {}
    for r in range(2, isqrt(n) + 1):
        while n % r == 0:
            out[r] = out.get(r, 0) + 1
            n //= r
        if r*r > n:
            break
    if n > 1:
        out[n] = 1
    return out

def divisors(f, k=1):
    ds = [1]
    for r, e in f.items():
        ds = [a * r**j for a in ds for j in range(k*e+1)]
    return ds

B = 10**7
prime = bytearray(b'\1')*B
prime[:2] = b'\0\0'
for k in range(2, isqrt(B)+1):
    if prime[k]:
        prime[k*k::k] = bytes(1+(B-1-k*k)//k)

def target(p, q):
    for x in range((p//(4*q)+1)*q, p//2+1, q):
        t = 4*x-p
        ds = divisors(factors(x//q))
        S = {a % t for a in ds} | {a*p % t for a in ds}
        if any(-q*v % t in S for v in S):
            return x

total, misses = 0, []
for p in range(1, B, 24):
    if not prime[p] or p % 840 not in (1,121,169,289,361,529):
        continue
    total += 1
    nr = (q for q in range(2,p) if prime[q] and pow(q,p//2,p) == p-1)
    d = next(nr)
    if target(p,d):
        continue
    misses.append(p)
    L = next(nr)
    Q = {q for i in range(1,(L+1)//2) for q in factors(p+4*d*i*i)
         if pow(q,p//2,p) == p-1}
    x, q = min((x,q) for q in Q if (x := target(p,q)))
    print(p, d, L, q, x)
assert total == 20513
assert misses == [3361,5881,21841,51769,59929,67369,210961,1083289]
```

## Related work checked December 12, 2026 UTC

[Liu](https://doi.org/10.5281/zenodo.24885066) gives the divisor-ratio criterion, and [Newton](https://doi.org/10.5281/zenodo.23760689) studies nonresidue factors and cross-shift obstructions. [Kastoris](https://doi.org/10.5281/zenodo.24695010) studies common divisors and reports almost-everywhere results for the least nonresidue as a Type I common divisor. When $v_q(x)=1$, such a common divisor prevents that particular completion from yielding the target for $q$. [Dahan's complementary forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) and [Hughes's fixed-offset Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) concern related divisor tests. The finite scan here is independent of those sources.
