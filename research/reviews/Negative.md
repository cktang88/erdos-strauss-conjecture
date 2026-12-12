# Independent review of the two negative-prime rows

December 12, 2026 UTC. [Negative.lean](../../ESC/Negative.lean), SHA-256 prefix `8eb957c70830` · [GlobalII.lean](../../ESC/GlobalII.lean), `205ad10a25a6`.

**The equivalence checks out. The stronger claim with the least nonresidue fails even for the union of the rows.** At $p=2521$ the least nonresidue is 11. None of the nine solutions up to permutation permits 11 in either row. Other prime choices work in both rows.

All eight public theorems in `ESC.Negative` and the newly public `ESC.GlobalII.negative_prime` passed an independent Lean run with only subsets of `propext`, `Quot.sound` and `Classical.choice`. The equivalence applies to one specified prime in the six Mordell classes. It needs no early-offset failure. The choice of negative prime depends on the solution and may differ between the two rows. The proof does not supply a solution at an arbitrary input. The exact valuation test and computations below are independent paper and numerical checks.

## What the Lean proof uses

For the fixed row put $x=(p+t)/4$. A divisor $r\mid x^2$ with $t\mid x+r$ gives opposite factors $a=x/h,b=r/h$ where $h=\gcd(x,r)$. Since $b\mid h$ and $t$ is coprime to $h$, one gets $ab\mid x$ and $t\mid a+b$. The sign follows from $t\equiv3\pmod4$, $b\equiv-a\pmod t$ and the character transfer for $4ab\mid p+t$.

For the reciprocal row the Type I identity gives $pt+1=4abd$ with $J(d,p)=-1$. Therefore $J(ab,p)=-1$. In either row some prime $q\mid ab$ has negative character. Removing **one occurrence** leaves a product of positive character. The product of the two remaining factors must divide the available cofactor. Separate divisibility would permit excess multiplicity. The reverse implications use explicit denominators or the second [window](../../ESC/Windows.lean).

## Exact criterion on a solution

Let $w$ denote the unique denominator **not divisible** by $p$ in Type II, or the unique denominator **divisible** by $p$ in Type I. Write the two other denominators as $y,z$. For a prime $q$ with $J(q,p)=-1$, the solution admits $q$ in its corresponding row exactly when
$$
q^2\mid w\quad\text{or}\quad v_q(y)\ne v_q(z).
$$
This tests a designated denominator that can differ from the smallest one. It is related to the earlier [ratio test](../Ratio.md).

To prove this, write $y=HA$, $z=HB$ with $\gcd(A,B)=1$. The original equation forces one or two multiples of $p$ by reduction modulo $p$ and the bound $1+1+1<4$.

* **Fixed, Type II.** Here $p\mid H$. We have $0<t=4w-p=w(p/y+p/z)\le2w$, so $w<p/2$. The equation gives $t(H/p)AB=w(A+B)$. Thus $AB\mid w$. Set $d=w/(AB)$ and use $\gcd(t,d)=1$ to obtain $A+B=kt$, $H=pdk$. Then $p+t=4ABd$ and the fixed sign argument gives $J(AB,p)=-1$.
* **Reciprocal, Type I.** Write $w=pW$ and take $A\le B$. The equation gives $4HABW=pW(A+B)+HAB$, so $AB\mid W$ since $p\nmid AB$. Put $d=W/(AB)$. Then $H(4ABd-1)=pd(A+B)$ with $p\nmid H$. Consequently $pt+1=4ABd$ and $Ht=d(A+B)$. Again $\gcd(t,d)=1$, giving $A+B=kt$ and $H=dk$. Since $t\equiv3\pmod4$ divides $A+B$, equality $A=B=1$ is impossible. Put $x=HA$ and $s=4x-p$. Then $st=4A^2d+1<4ABd-1=pt$, so $p/4<x<p/2$. Thus $2Ad\le2x<p$ and $t\le4A^2d+1\le(p-1)^2+1<p^2$. The [Type I sign](../../ESC/Remaining.lean) at $s$ gives $J(d,p)=-1$ and hence $J(AB,p)=-1$.

Any pair producing this solution has factors $a,b$ proportional to $A,B$ up to exchange, by the two denominator formulas. In the reciprocal construction $p\nmid ab d$ and $k=p(a+b)/(4abd-1)<p$, so the other two denominators are indeed coprime to $p$. In both constructions $a=lA,b=lB$ for an integer $l$ with $l^2\mid d$. Conversely every such $l$ works by replacing $d,k$ by $d/l^2,lk$. Thus if $q\mid AB$ take $l=1$, and otherwise $q$ is available exactly when $q^2\mid d$, by taking $l=q$. Since $q\ne p$, this proves the criterion. The signs persist under square scaling.

## Controls

The counts below are distinct sorted triples supporting the specified prime, with either choice of orientation allowed. All four inputs survive the first four offsets.

| $p$ | Least nonresidue | Fixed | Reciprocal |
|---:|---:|---:|---:|
| 1201 | 11 | 1 | 2 |
| 2521 | 11 | 0 | 0 |
| 7561 | 13 | 0 | 1 |
| 87481 | 29 | 2 | 0 |

At $2521$, unrestricted witnesses $(t,q,u,v,d)$ are $(31,29,2,1,11)$ for Fixed and $(27,17,91,1,11)$ for Reciprocal. In both cases 11 is in $d$. Of the three Type II and six Type I triples, only two have $11\mid w$. They have $(w,y,z)=(638,55462,804199)$ and $(42899857,748,4004)$. In each $11\parallel w$ and the two other valuations agree.

The earlier [ratio test](../Ratio.md) at $2521$ does pass with 11 from $(638,51997,23833534)$, because $11\mid638$ but $11\nmid23833534$. Here the distinguished denominator in the reciprocal test is $23833534$. Conversely $3361$ misses that earlier test at 11 but has reciprocal witness $(119,11,9,10,101)$.

## Reproduction without a loop up to $p^2$

For the smallest denominator $x$ in the range proved above, put $s=4x-p$, $b=px$. The other two denominators $Y,Z$ satisfy $(sY-b)(sZ-b)=b^2$. Splitting the two copies of $p$ equally gives factors $pr,px^2/r$ and requires $s\mid x+r$. Putting both copies in the first factor gives $p^2r,x^2/r$ and requires $s\mid4r+1$, since $p\equiv4x\pmod s$. Here $r\mid x^2$ in both cases and $s$ is coprime to $b$, so one congruence gives the other. This enumerates the reciprocal row using only square divisors below the linear bound on $x$. The sets remove duplicates if another denominator also lies in range.

Run from the repository root. The branch counts below 50,000 for all 137 primes in the six classes are 125 passing both, one Fixed only, ten Reciprocal only and one passing neither. I independently obtained the same failures by testing the factors in the two definitions, reducing the reciprocal search via $r=A^2d\mid x^2$ and $st=4r+1$. It suffices there to remove square factors of $d$, multiplying $A,B,k$ by their square root, since this cannot lose a specified divisor of $AB$.

```python
from collections import Counter
from math import gcd
from scripts.probe import primes_below, nonresidues, divisors_of_square

def triples(p):
    for x in range(p//4+1, p//2+1):
        s, b = 4*x-p, p*x
        for r in divisors_of_square(x):
            if (x+r) % s == 0:
                yield x, (b+p*r)//s, (b+p*(x*x//r))//s
            if (4*r+1) % s == 0:
                yield (b+p*p*r)//s, x, (b+x*x//r)//s

def test(p):
    q = next(nonresidues(p))
    rows = [set(), set()]
    for w, y, z in triples(p):
        assert 4*w*y*z == p*(w*y+w*z+y*z)
        if w % (q*q) == 0 or (y*z//gcd(y,z)**2) % q == 0:
            rows[int(w%p == 0)].add(tuple(sorted((w,y,z))))
    return q, len(rows[0]), len(rows[1])

for p in (1201, 2521, 7561, 87481):
    print(p, test(p))
print(Counter((bool(f), bool(r)) for _, f, r in
              map(test, primes_below(50000))))
```

I refreshed arXiv and GitHub before reviewing, including [Dahan's divisor tests](https://arxiv.org/abs/2608.24035v2), [fixed-shift Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and a [finite search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). The checks above use the repository's definitions.
