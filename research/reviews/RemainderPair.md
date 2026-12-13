# Referee check of the remainder pair

**Pass.** I replayed [RemainderPair.lean](../../ESC/RemainderPair.lean) at SHA-256 prefix `6e7e186a7de2` and checked the [paper](../RemainderPair.md) against [Remaining.lean](../../ESC/Remaining.lean). All four public theorems, plus `quick_or_tight`, `conjecture_iff_primes` and `sol_of_not_mordell`, report only `propext`, `Classical.choice` and `Quot.sound`. The normalization, bounds and enumeration below are outside Lean.

## Lean scope

Although the existential definition permits zero indices, positivity of the natural subtraction forces $ab>0$ and makes the subtraction exact. The quotient multiplier is positive because $F_a+F_b+1>0$. The expansion and the three displayed denominators in `solve` therefore work for every positive input, without primality assumptions.

In `of_tight` the substitution is $u=c$, $v=b$. The relations $s+p=4cad$, $sb=ap+c$ give $4cdab=p(a+b)+c$. The Lean proof derives $e\ge3$ directly from $se=4a^2d+1$ and $s\equiv3\pmod4$. Thus $c<a+b$, and $T=r_a b+r_b a+c$ is positive and strictly below $2ab$. The quotient squeeze forces $T=ab$. Neither index needs to be below $p$. The proof of `conjecture_iff` uses the Mordell classes to get $3\mid M$ and uses failure of QuickII only to choose the tight branch. It leaves the existence of the two indices open.

## All primitive and nonprimitive hits

Suppose $p$ is prime with $p\equiv1\pmod4$. From any match,
$$
c(4dab-1)=p(a+b).
$$
If $p\mid c$, all three constructed denominators are multiples of $p$, which after scaling would express 4 as a sum of three positive unit fractions. Therefore $p\nmid c$, $c\mid a+b$, and $4dab=pe+1$ with $e=(a+b)/c\equiv3\pmod4$. In particular $p\nmid abd$. Every match has exactly one denominator divisible by $p$, and both Farey fractions $r_a/a$ and $1-r_b/b$ are reduced.

For $g=\gcd(a,b)$ one has $g\mid c$ from the determinant formula. The replacement
$$
(c,a,b,d)\longmapsto(c/g,a/g,b/g,dg^2)
$$
preserves the three denominators and the equation. Conversely all lifts of a primitive tuple $(C,A,B,D)$ arise from $g^2\mid D$ by reversing this operation. The argument with $T$ recovers the remainder match in both directions since $e$ is unchanged. Nonprimitive pairs do occur. At the Mordell prime $96601$, the tuples $(1,1,22,25248)$ and $(2,2,44,6312)$ give the same denominators.

To check recovery from an arbitrary triple having exactly one multiple of $p$, write $x=ha,y=hb,z=pdk$ with $h=\gcd(x,y)=cd$ and $d=\gcd(x,y,z)$. Then $\gcd(c,k)=1$ and clearing denominators gives
$$
4habk=cab+pk(a+b).
$$
Hence $k\mid ab$. Conversely $ab\mid k$ since $\gcd(ab,p(a+b))=1$. Thus $k=ab$, proving the claimed primitive recovery.

## Independent enumeration at 2521

Sort $a\le b$ and put $x=dca$, $s=4x-p$. Then $sb=pa+c>0$. Since $e\ge3$, $c\le(a+b)/3\le2b/3$, hence $s\le p$, with equality excluded modulo 4. Thus $p/4<x<p/2$, $a<p/2$ and $b\le(p+1)x/(4x-p)\le(p+1)(p+3)/12$.

I tested the following finite search independently of the product-test script.

~~~python
from math import gcd
p = 2521
out = []
for x in range(p//4 + 1, p//2 + 1):
    for c in range(1, x + 1):
        if x % c:
            continue
        for a in range(1, x//c + 1):
            if x % (c*a):
                continue
            d = x//(c*a)
            b, rem = divmod(p*a + c, 4*x - p)
            if rem or b < a:
                continue
            assert c == a*b - (p%a)*b - (p%b)*a
            assert 4*c*d == p//a + p//b + 1
            out.append((c, a, b, d, gcd(a, b)))
print(sorted(out))
~~~

The output agrees with all six listed tuples, each with gcd 1, and gives no other pair. Determinant one fails at this prime. QuickII succeeds there, so this control leaves the conditional determinant-one question unanswered.
