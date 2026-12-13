# Review of the two negative occurrences

I rebuilt [Encounter.lean](../../ESC/Encounter.lean) at SHA-256 prefix `da41b79cd9c5` and checked all seven public theorems with `#print axioms`. All used only subsets of `propext`, `Quot.sound` and `Classical.choice`. **No gap found.** Both orientations and repeated occurrences matter even at primes in the six Mordell classes. The equivalence leaves the two universal `Need` statements open.

## Signs, ordering and bounds

A [primitive hit](../Unitary.md) gives $4dav=pt+1$ and $J(d,p)=-1$. For odd $p$, $J(4,p)=1$ and $J(4dav,p)=1$, so $J(av,p)=-1$. Choose a negative prime $q\mid av$ and independently a negative prime $r\mid d$. It is possible that $q=r$. In that case the two selected occurrences are backed by $q^2\mid dav$. The coprimality of $a,v$ says nothing about overlap with $d$. Removing the two occurrences leaves positive product character in $m$.

The role of $y$ is to carry the chosen $q$, regardless of which of $a,v$ is smaller. Set $x$ to the other factor, $y=qz$, $d=rw$. Then
$$
m=wxz,\qquad D=wx^2,\qquad E=wz^2.
$$
Here $D\ge4$ because both original factors exceed one. The two restored quantities are $L=4rD=4dx^2$ and $R=4rq^2E=4dy^2$. Their product is $(pt+1)^2$. This also shows $R\equiv-1\pmod t$ whenever $L\equiv-1\pmod t$. Interchanging $D$ and $E$ without moving the $q^2$ multiplier need not work.

For $a<v$, the bound $t^2\le4da^2$ is strict because equality would give $t\mid1$ with $t\equiv3\pmod4$. The stronger $dt^2<p^2$ implies $3t<p$ via $d\ge11$. Thus $2pt+1<p^2$, giving
$$
(4da^2)(4dv^2)=(pt+1)^2<(t^2+1)p^2\le4da^2p^2.
$$
This bounds the larger restored quantity, so either orientation satisfies both strict bounds. Also $r\le d$ transfers $rt^2<p^2$.

Conversely $rD\mid(rm)^2$ follows from $D\mid m^2$. The [one-prime test](../../ESC/Mixing.lean) with $p t+1=4q(rm)$ gives $u v\mid rm$ and $t\mid u+qv$. Hence $u,qv$ are valid opposite factors. No sign, coprimality of $q,r$, or size bounds are needed in this direction. Obtaining `HitAt` at this same index uses both `Core` and failure of `First`. In the final implication there are only classes 1 and 4 modulo 5. The extra hypothesis concerning the [test at 11](../SmallRoot.md) is needed only in class 1.

## Counterexamples to restrictions of the test

Each row below is the **unique** witness for the specified $(p,t)$ in the bare `Test`. I checked the four positive statements separately in a temporary Lean file with `norm_num` for the signs and primality and `decide` for the arithmetic. Uniqueness is by enumeration outside Lean.

| $p$ | $t$ | $q$ | $r$ | $m$ | $D$ | $E$ |
|---:|---:|---:|---:|---:|---:|---:|
| 7561 | 239 | 37 | 37 | 330 | 27225 | 4 |
| 5881 | 55 | 19 | 19 | 224 | 1024 | 49 |
| 1201 | 71 | 11 | 17 | 114 | 1444 | 9 |
| 1009 | 47 | 13 | 19 | 48 | 128 | 18 |

At $7561$, $K_{239}=2\cdot3\cdot5\cdot11\cdot37^2$ has just one negative prime. The ordered factors $(a,v,d)=(74,165,37)$ require removing $q$ from the smaller side. In fact $L=4029300>810448=R$. At $5881$ the composite offset 55 gives $(a,v,d)=(32,133,19)$ and $L<R$. At $1201$ and $1009$, exchanging the two distinct negative primes kills the witness at that offset.

All four inputs are outside `Core`. In the same order the fixed Type II witnesses $(i,x,b)$ are $(5,1895,5),(3,1473,1),(6,306,108),(1,253,11)$. Each satisfies $3i^2\le\lfloor p/4\rfloor$, $x=\lfloor p/4\rfloor+i$, $b\mid x^2$ and $4i-1\mid x+b$. The examples concern a fixed offset and cannot rule out the existence of a distinct-prime witness elsewhere.

```python
from math import isqrt

def divs(n):
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            yield i
            if i*i<n: yield n//i

for p,t in ((7561,239),(5881,55),(1201,71),(1009,47)):
    assert set(divs(p))=={1,p}
    K=(p*t+1)//4
    N=[q for q in divs(K) if set(divs(q))=={1,q} and q>1 and pow(q,p//2,p)==p-1]
    for q in N:
        for r in N:
            if K%(q*r) or r*t*t>=p*p: continue
            m=K//(q*r)
            for D in divs(m*m):
                E=m*m//D
                L=4*r*D
                R=4*r*q*q*E
                if D>=4 and (L+1)%t==0 and t*t<L<p*p and t*t<R<p*p:
                    print(p,t,q,r,m,D,E)
```

## Independent check of the 127-offset experiment

I reviewed [encounter.py](../../scripts/encounter.py) at SHA-256 prefix `f28bf51055e0`. Its factorization table suffices because $t<4\ell\cdot127$ gives $K/\ell<127p$. The least nonresidue is prime, so each call to `test` passes prime factors of $K$ with the specified signs. When the two are equal, checking the second occurrence before subtracting the multiset is essential. The large cofactor primes cannot repeat between the 127 indices since a repeated factor must divide the difference of indices. The smaller candidate primes from 11 through 113 can collectively cover at most $\sum_r\lceil127/r\rceil=100$ indices.

For an independent calculation I used SymPy's prime and divisor lists, binary Jacobi symbols and direct enumeration of the least $t_0$. I checked all four early offsets by testing the divisor support of $p(p+t)/4$ against its negative modulo $t$. I then enumerated coprime opposite pairs $a<v$ of divisors of $K$ and set $d=K/(av)$. This avoids generating the divisors of either $K^2$ or $m^2$.

Indeed a divisor $C$ of $K^2$ gives $d=\gcd(C,K^2/C)$ and $(C,K^2/C)=(da^2,dv^2)$ up to orientation. The sum condition follows by cancelling $4da$ from $4da(a+v)$ modulo $t$. The shorter divisor test is $4da^2>t^2$ with $a<v$. For the two-prime test I tried both orientations $(A,V)$ of $(a,v)$ with
$$
C=dA^2=rD,\qquad dV^2=rq^2E.
$$
Thus $r\mid d$, $D=(d/r)A^2\ge4$, and **either** $q\mid V$ **or** $q^2\mid d/r$ suffices for $E$ to be integral. I also checked both size bounds and $rt^2<p^2$.

At $10^6$ there were 266 inputs, 33,223 eligible rows, 15,307 prime exclusions, 26,076 rows with a large negative cofactor prime and 13,092 rows with both. The minimum number of distinct large negative cofactor primes across the full block was 71. The successive (rows, inputs) counts were $(884,258),(874,258),(566,242),(275,178)$ for the short divisor, any ordered pair, retained seed and retained seed with a large second prime. Every reported count matched.

One additional check concerns the prime cutoff before the two-prime test. At a Mordell prime and $t\ge19$ the bare `Test` already implies that cutoff. To see this directly, write $D=wx^2,E=wz^2$ with $w=\gcd(D,E)$, $y=qz$ and $d=rw$. Then $K=dxy$ and $t\mid x+y$. Every prime dividing $x$ or $y$ meets the bound by the restored sizes and $r\ge11$. For a prime $s\mid d$ with $d\ge2s$, use $xy\ge x+y-1\ge t-1$. Otherwise $d=s$ forces $w=1$, $x\ge2$ by $D\ge4$, and $y\ge q\ge11$. Now $xy\ge2(x+y-2)$. In either case $pt+1\ge8s(t-2)$, implying $p>7s$. This argument on the bare test is on paper. The [Lean prime bound](../../ESC/PrimeBound.lean) works directly from a normalized hit.

I repeated the independent computation at $10^7$. All figures in the [experiment table](../Encounter.md) matched, including the 1,732 inputs, 218,987 eligible rows and the 75,228 eligible rows with a large negative cofactor prime that fail the cutoff. The minimum large-prime count remained 71. There was no bare two-prime hit on a row excluded by the cutoff.
