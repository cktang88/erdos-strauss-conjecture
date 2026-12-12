# Can the lift be removed?

Use the notation of [Inverse.lean](../ESC/Inverse.lean). A zero-lift hit means $0<2g<p$, $0<r,t<4g$, $4g\mid p+r$, $rt=4gc+1$ and $c\mid g$. For a lifted hit the actual factors $s,e$ satisfy

$$ se=4ga+1,\qquad p+s=4gu,\qquad a\mid g. $$

One factor may exceed $4g$. Its least positive residue and the other factor are $r,t$ in the same order. Here we ask whether a zero-lift replacement can preserve part of this data. The underlying Type I factorization is discussed in [Remaining](Remaining.md) and [Elsholtz–Tao, §3](https://arxiv.org/abs/1107.1010). I also searched OpenAlex and GitHub for inverse tests and divisor ratios, including [cross-shift constraints](https://doi.org/10.5281/zenodo.23760688) and [Hughes's Lean development](https://github.com/mathdiscoveries/erdos-straus-type-ii). The following checks concern the specific bounds in `Inverse.Data`.

## Removing common factors

Assume $s<p$. For every $h\mid\gcd(a,u)$ replace $(g,a,u)$ by $(hg,a/h,u/h)$. Both identities and divisibility persist, and $4hg\le4gu=p+s<2p$. Thus if $h>\lfloor\max(s,e)/(4g)\rfloor$, we obtain a zero-lift hit preserving $s,e$. Taking the full gcd makes the new $a,u$ coprime. In fact the resulting modulus is maximal for these two factors. Any replacement $G$ divides both $(p+s)/4=gu$ and $(se-1)/4=ga$, hence divides $g\gcd(a,u)$.

For `lift_example` at $p=9666001$, the lift has $g=169$, $a=13$, $s=799$, $e=11$, $u=14300$. Taking $h=13$ gives $(G,r,t,c)=(2197,799,11,1)$. The miss at $g=169$ alone cannot exclude removing this lift.

## Two obstructions after normalization

These primes pass the four initial filters. Both have $\gcd(a,u)=1$. For each row **every zero-lift hit changes both actual factors in their respective positions**. The same holds for the reduced coordinates $r,t$. Position matters. At $p=1564921$ the hit $(G,R,T,C)=(2038,263,31,1)$ reuses the first factor 31 as the second.

| $p$ | $g$ | $(r,t,c)$ | $a$ | $(s,e)$ | $u$ | Other zero-lift $(G,R,T,C)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1564921 | 629 | (31,487,6) | 37 | (31,3003) | 622 | (264,71,119,8) |
| 6441481 | 169 | (123,11,2) | 13 | (799,11) | 9530 | (17,23,3,1) |

At fixed first factor $R$ a candidate $G$ divides $(p+R)/4$. At fixed second factor $T$, multiply $p+R\equiv0\pmod{4G}$ by $T$ and use $RT\equiv1$ to obtain $G\mid(pT+1)/4$. The following Python 3.8+ check exhausts these finite sets using trial division.

```python
from math import gcd, isqrt

def divisors(n):
    return {v for i in range(1, isqrt(n)+1) if n % i == 0
              for v in (i, n//i)}

def zero(p, G):
    R, T = -p % (4*G), pow(-p, -1, 4*G)
    C = R*T // (4*G)
    return (R, T, C) if C and G % C == 0 else None

for p, g, a, s, e, u, G, hit in [
    (1564921, 629, 37, 31, 3003, 622, 264, (71,119,8)),
    (6441481, 169, 13, 799, 11, 9530, 17, (23,3,1))]:
    assert divisors(p) == {1,p} and p % 840 in (1,361)
    for q in (3,7,11,15):
        x = (p+q)//4
        assert all((x+b*d) % q and (4*b*d+1) % q
                   for b in divisors(x) for d in divisors(x))
    assert 2*g < p and g % a == 0 and gcd(a,u) == 1
    assert s*e == 4*g*a+1 and p+s == 4*g*u
    r, t = s % (4*g), e % (4*g)
    c = r*t // (4*g)
    assert 22*c < g and 11*a <= g and a-c in (r,t) and g % c
    for R in {r,s}:
        assert not any(zero(p,H) for H in divisors((p+R)//4)
                       if R < 4*H and 2*H < p)
    for T in {t,e}:
        assert not any(zero(p,H) for H in divisors((p*T+1)//4)
                       if T < 4*H and 2*H < p)
    assert 2*G < p and zero(p,G) == hit
```

The final column witnesses a successful replacement with both coordinates changed. Whether every Type I solvable prime $p\equiv1\pmod4$ admits *some* zero-lift hit remains unsettled by this argument. Neither example assumes failure of `QuickII`.
