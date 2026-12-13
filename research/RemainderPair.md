# Choosing the two factors before the multiplier

[Open implication](Numerator.md) · [Earlier norm identity](NormDivisor.md) · [Short parameters](Remaining.md)

[Lean test](../ESC/RemainderPair.lean) · [Referee report and normalization](reviews/RemainderPair.md)

**Checked equivalence.** Assume $p=4M+1$ is prime in the Mordell classes, and **QuickII** fails. For each positive integer $a$ write $p=F_a a+r_a$ with $0\le r_a<a$. Then solvability at $p$ is equivalent to the existence of two positive indices $a,b$ with
$$
c=ab-r_a b-r_b a>0,\qquad 4c\mid F_a+F_b+1 .
$$
The search uses the same list twice. In particular the divisor $c$ and the multiplier $d$ are both determined by the pair. One need not factor a norm, select a nonresidue, or assume the two indices coprime.

## Proof

If the test succeeds, take $4cd=F_a+F_b+1$. Multiplying by $ab$ gives
$$
4cdab=p(a+b)+c.
$$
Thus $dca,dcb,pdab$ are the required denominators. This construction works for any positive $p$.

Conversely [quick_or_tight](../ESC/Remaining.lean) gives positive $a,b,c,d,e$ with $a+b=ce$, $4dab=pe+1$, where $b=v,c=u$ in **TightI**. The second identity follows by multiplying $s+p=4cad$ by $b$, using $sb=ap+c$ and cancelling $c$. Thus $e\equiv3\bmod4$ and $c\le(a+b)/3<ab$. Put
$$
T=r_a b+r_b a+c.
$$
The preceding identity gives $T=(4cd-F_a-F_b)ab$. We have $0<T\le2ab-a-b+c<2ab$, forcing $T=ab$. This proves both tests, including the cases $a=1$ or $b>p$.

For a pair coming from **TightI**, the coefficient $d$ has negative character. A negative prime dividing $d$ supplies [the larger numerator](Numerator.md). The calculation never tries to determine this prime from $p$ alone.

The proof through this point is checked in Lean. The geometric interpretation and computations below are outside Lean.

## A concrete collision to seek

Group indices by the residue of $F_a$ modulo $4k$, for any $k>0$. Match a group to the one with residue $-1-F_a$. On the left of a match put $r_a/a$, on the right $1-r_b/b$. Their oriented determinant is $c$. Any positive determinant dividing $k$ suffices. For $k=1$ one can use adjacent fractions of the full Farey sequence if both fractions are in lowest terms. Adjacency within the sampled points alone does not give determinant one.

The first construction to test is a pair with $k=1$ or $2$ coming from a gap in these ordered lists and using **QuickII** failure to rule out intervening points. For $k=2$ a positive gap at most $2/(ab)$ suffices. Any argument has to keep the quotient residues. A small absolute gap with no relation to $ab$ does not suffice.

**Control.** Restricting to determinant one already fails without the Type II exclusion. At $p=2521$ there are exactly six primitive possibilities for $(c,a,b,d)$ with $a\le b$ from solutions having just one multiple of $p$.
$$
(2,1,29,326),\ (2,7,159,47),\ (2,27,43,19),\
(4,3,329,53),\ (4,17,91,11),\ (11,2,163,29).
$$
Indeed a test with $c=1$ gives $4dab=p(a+b)+1$, so $p\nmid ab$ and $\gcd(a,b)=1$. Its parameters must occur in this list. The prime does have Type II solutions. The enumeration is independent of the determinant search and uses the [full product test](LeastSupplier.md).

~~~python
from math import gcd
from scripts.least_supplier import triples
p = 2521
for xyz in triples(p, 4):
    if sum(t % p == 0 for t in xyz) != 1:
        continue
    x, y = [t for t in xyz if t % p]
    h, d = gcd(x, y), gcd(*xyz)
    c, a, b = h//d, x//h, y//h
    assert c == a*b - (p%a)*b - (p%b)*a
    assert 4*c*d == p//a + p//b + 1
    print(c, a, b, d)
~~~

The equivalence retains the full Type I existence problem. Only a proof that the required two indices occur together would close this route.

## A shared intermediate fraction

There is a useful necessary condition on paper for primitive matches. Let $L=r_a$, $R=b-r_b$, so $aR-bL=c$. By the [normalization argument](reviews/RemainderPair.md) take $\gcd(a,b)=1$ and $m=(a+b)/c$. Then $h=(L+R)/c$ is an integer. Indeed
$$
a(L+R)=bL+aL+c=c(mL+1)
$$
and $\gcd(a,c)=1$ since $c\mid a+b$. Thus
$$
ah-mL=1,\qquad mR-bh=1,\qquad \frac{L}{a}<\frac{h}{m}<\frac{R}{b}.
$$
Even when the original determinant exceeds one, each half has determinant one. At $(p,c,a,b)=(2521,2,7,159)$ this gives $1/7<12/83<23/159$. The intermediate fraction need not itself occur among the two required remainders at $m$. Here $2521\bmod83=31$.

A construction can therefore start with a reduced $h/m$ and search on its two sides, taking $a,b$ in opposite inverse classes modulo $m$. The two unit determinants require $a\mid pm+1$ and $b\mid pm+1$. Choose them coprime and retain $4ab\mid pm+1$, allowing for the extra factor of 4 if one divisor is even. Conversely this product condition and $m\mid a+b$ already give a solution with $c=(a+b)/m$ and $d=(pm+1)/(4ab)$. The ordering argument alone does not supply these divisors. This connects the ordering problem to the [reciprocal factor test](Unitary.md).

## Test against the external hard list

I checked the [pinned Pasky list](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/data/z53/hcshifts/hard_primes_list.txt). Its 161 prime entries in the six classes all have a match with $a\le14$, $c\in\{1,2\}$. Only 2521 needs the second determinant in this test. The list was selected for a different question.

**This rule fails at $991201$.** The first indices for determinants 1 and 2 are 22 and 19. There are hits $(c,a,b,d)=(1,22,703433,11264),(2,19,15603,6529),(3,1,2588,82632)$. This prime has a Type II hit at $i=40,r=200$ since $200\mid40^2$ and $159\mid991201+800$. The example excludes the bounded rule, leaving both unrestricted indices and the Type II exclusion available.

To reproduce with SymPy and a local copy of the linked text file, use the following code. For a fixed $a,c$ every possible $b$ divides $pa+c$. This includes $b>p$ and tests both orders.

~~~python
from pathlib import Path
from sympy import divisors, isprime

def first(p, c, limit):
    for a in range(1, limit+1):
        for b in divisors(p*a+c):
            if c == a*b - (p%a)*b - (p%b)*a and (p//a+p//b+1) % (4*c) == 0:
                return a

assert isprime(991201)
assert [first(991201, c, 22) for c in (1, 2, 3)] == [22, 19, 1]
rows = map(int, Path("hard_primes_list.txt").read_text().split())
ps = [p for p in rows if p%840 in (1,121,169,289,361,529) and isprime(p)]
assert len(ps) == 161
assert [p for p in ps if first(p, 1, 14) is None] == [2521]
assert first(2521, 2, 14) == 1
~~~

The useful distinction for a proof is whether the match uses the Type II exclusion. In a hypothetical failure of **QuickII**, neither $ca$ nor $cb$ can divide $M$. Indeed $s=4cad-p$ satisfies $sb=pa+c$. If $ca\mid M$ then $4ca\mid s+1$, giving [quick_of_linear](../ESC/Remaining.lean). Swap $a,b$ for the other implication. This excludes every bounded test of this form at a putative failure with $M$ divisible by all the proposed products. There is no claim such a failure exists.
