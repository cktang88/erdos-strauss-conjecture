# Review of the squarefree Type I reduction

**December 11, 2026.** [Squarefree.lean](../../ESC/Squarefree.lean) correctly proves that, on primes satisfying `ThirdResidual`, `TightI` and `SquarefreeHit` are equivalent. The exact open step `Missing` asks for this hit only when both short Type II tests fail. The equivalence alone gives no such existence theorem.

The divisibilities match [Elsholtz–Tao, Proposition 2.3](https://arxiv.org/pdf/1107.1010v6#page=13) and [Dahan, (5) and Proposition 2.10](https://arxiv.org/pdf/2608.24035v2#page=6). In the forward direction, replacing $D=k^2d$ by its squarefree part and multiplying both $a$ and $u$ by $k$ preserves $a^2D$ and $uaD$. The character follows from `typeI_sign`. The offset is $3\bmod 4$ and the exclusions at 3, 7, 11 force $s\ge15$. Conversely, setting $u=(s+p)/(4ad)$ gives $ap+u=u(4a^2d+1)-as$, divisible by $s$. This reconstructs the linear certificate. I contributed this reverse check during review. The squarefree part here need not equal the original common divisor in [Kastoris's nonresidue result](https://doi.org/10.5281/zenodo.24695011). Recent [squarefree denominator-ratio work](https://doi.org/10.5281/zenodo.24619803) and [Lean sieve estimates](https://github.com/mathdiscoveries/erdos-straus-type-ii) concern Type II.

[Least.lean](../../ESC/Least.lean) correctly excludes $d=13$ at $p=2689$. The bounds imply $52au=s+2689<5378$, hence $au\le103$, so the table covers all feasible positive pairs. Both $(d,a,s)=(26,1,15)$ and $(17,15,1391)$ work. I checked the second in Lean. The prime **passes** `QuickII` at index 4. Thus the example rules out always choosing the least nonresidue on the whole residual set. It leaves the smaller domain in `Missing` untouched.

I rebuilt Remaining, Squarefree and Least with Lean 4.36.0. The five public theorems of Squarefree and `least_fails_2689` used only `propext`, `Classical.choice` and `Quot.sound`. Reviewed SHA-256 prefixes for Squarefree and Least were `73af4b565872` and `8c4782624ff8`.

## Reproducible search

At $p=2451289$ the first Type I hit has $(d,a,s)=(122566,1,31)$ with $d=2\cdot61283$. Type II first succeeds at index 18. This tests the usefulness of composite squarefree factors at short offsets. Below $10^7$, 2681 primes survive the three initial exclusions. All have a short Type II hit. The largest first index is 27, attained at 8803369. These are finite Python checks. Run with Python 3.10+ and SymPy.

```python
from math import isqrt
from sympy import divisors, isprime

def rows(p):
    for i in range(1, isqrt(p//12) + 1):
        s, x = 4*i-1, p//4+i
        dual = any((p+4*r)%s == 0 for r in divisors(i*i))
        fixed = any((x+r)%s == 0 for r in divisors(x*x))
        if dual or fixed:
            return i
    return 0

def early(p):
    for s in (3, 7, 11):
        x = (p+s)//4
        if any((x+r)%s == 0 or (4*r+1)%s == 0 for r in divisors(x*x)):
            return True
    return False

H = [(rows(p), p) for q in range(0, 10**7, 840) for r in (1,121,169,289,361,529)
     if (p := q+r) < 10**7 and isprime(p) and not early(p)]
print(len(H), sum(i == 0 for i,p in H), max(H))
assert (18, 2451289) in H
assert [(s,c) for s in range(3,32,4) for c in divisors(((2451289+s)//4)**2)
        if (4*c+1)%s == 0] == [(31,122566)]
```
