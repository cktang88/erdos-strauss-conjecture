# Review of the complete projected column list

**Pass.** I checked [the Python generator](../../scripts/projective_span.py) at SHA-256 prefix `398731b3056a` and replayed [the Lean file](../../ESC/AllColumns.lean) at `3e5eb921cbf2`. The five theorems use only `propext`, `Classical.choice` and `Quot.sound`. Lean checks normalization, the reciprocal bound and sign formulas, and the three-cell witness. The list completeness argument and independent exhaustive count below are outside Lean.

## Exhaustiveness

For a prime $p\equiv1\bmod4$ the common factor of the two original divisors is a unit modulo $t$. Indeed $4K=pt+1$ implies $\gcd(K,t)=1$, and $4K=p+t$ with $0<t<p$ has the same consequence by primality. Cancellation thus preserves the simultaneous sign class and strips a square from the product. Equal divisors give zero columns. Order the remaining primitive divisors $a<b$. Their product divides $K$, so write $K=abd$.

* Direct rows have $p<4abd<2p$. These are exactly the script's strict bounds after integer rounding and enforcing $a<b$.
* Reciprocal rows have $4abd=pt+1$, $kt=b\pm a$ with $k\ge1$. From $2ad(b-a)\ge2$ we get $2adkt\le2ad(b+a)<pt$. In particular $2adk<p$. Multiplication by $k$ gives $(4adk-p)b=k\pm pa$. The coefficient cannot vanish. For the plus sign it is positive. In the minus case $k\le b-a<b$, so the right side is less than $b$ and the coefficient must be negative. Python's signed `divmod` detects exact division with either sign. The second division and the positivity and coprimality checks reconstruct valid rows.

There is no omitted offset bound in this reasoning. The primality hypothesis matters in the direct cancellation proof. The script's worked input passes a separate trial-division test.

## Independent enumeration and stronger minimum

For $14401$ I generated direct rows by listing all divisors of $(p+t)/4$ at every $t=3,7,\ldots,p-2$. On reciprocal rows I used $2ad<p$ and the **different search** $b\equiv za\bmod t$ with $z=\pm1$, whence $t\mid4da^2-z$. I enumerated those divisors and recomputed $b$ by exact division. The resulting set matched the script cell for cell. There are 35 direct and 315 reciprocal cells on 277 offsets, 322 distinct binary columns and at most eight distinct columns per offset. Squaring all nonzero residues gave first missing unit 11.

I enumerated all subset sums on each offset, retaining both row types together. No single offset generates the target even after adjoining the classes of $2,3,5,7$. Two offsets then suffice since the two direct cells at 31 and 359 give
$$
(11\cdot82)(10\cdot369)=11\cdot5\cdot246^2.
$$
Without those free classes, even the union of **any two offsets** fails, allowing arbitrarily many cells on them. The check used all $\binom{277}{2}=38226$ unions. Adding the reciprocal cell $(1,320)$ at 319 supplies $320=5\cdot8^2$. Thus three offsets and three cells are both minimal without free primes. This concerns the target 11. The cell at 31 is itself an ordinary hit since $11+82=3\cdot31$.

The following short reproduction uses the repository's trial division and divisor list helpers, with direct subset summation in place of binary elimination. Run with `PYTHONPATH=scripts`.

~~~python
from collections import defaultdict
from itertools import combinations
from math import gcd
from cosets import prime_factors
from fiber import divisors
from projective_span import pairs

p = 14401
D = lambda n: divisors(prime_factors(n))
V = lambda n: frozenset(q for q,e in prime_factors(n).items() if e%2)
assert min(set(range(1,p)) - {x*x % p for x in range(1,p)}) == 11
cells = set()
for t in range(3,p,4):
    for x,y in combinations(D((p+t)//4),2):
        a,b = sorted((x,y))
        if gcd(a,b)==1 and a%t in (b%t,-b%t):
            cells.add((t,"direct",a,b))
for d in range(1,p//2+1):
    for a in range(1,p//(2*d)+1):
        for z in (-1,1):
            for t in D(4*d*a*a-z):
                if t%4 != 3:
                    continue
                b,r = divmod(p*t+1,4*a*d)
                if r==0 and a<b and gcd(a,b)==1 and (b-z*a)%t==0:
                    cells.add((t,"reciprocal",a,b))
assert cells == set(pairs(p)) and len(cells)==350
W = defaultdict(set)
for t,kind,a,b in cells:
    W[t].add(V(a)^V(b))
assert len(W)==277 and sum(row=="direct" for _,row,_,_ in cells)==35
assert len(set.union(*W.values()))==322 and max(map(len,W.values()))==8
def sums(C):
    S = {frozenset()}
    for c in C:
        S |= {v^c for v in S}
    return S
assert all(x-{2,3,5,7}!={11} for C in W.values() for x in sums(C))
assert all(frozenset({11}) not in sums(C|E) for C,E in combinations(W.values(),2))
~~~

## General relations for a separating sign

Here is a way to eliminate some coordinates **before** generating the whole matrix. Let $k\mid(p-1)/4$, $q\mid p-k$ and $q\equiv1\bmod4k$. Then $\nu(q)$ already lies in the span of two positive-orientation reciprocal columns. Indeed put
$$
b=\frac{p-k}{q},\qquad t=\frac{b-1}{k},\qquad d=\frac{p-q}{4k}.
$$
Since $b\equiv1-k\bmod4k$, we have $b>1$ and $t\equiv3\bmod4$. Also $d$ is a positive integer and $4db=pt+1$. The pair $(1,b)$ is occupied. Combine it with the same construction at $q=1$ to cancel $\nu(b)$ and get $\nu(q)$.

In particular at $k=1$, every prime $1\bmod4$ dividing $p-1$ is forced positive for every multiplicative sign annihilating the columns. All prime divisors $3\bmod4$ of $p-1$ must receive the same sign, using products of two distinct such primes. At a Mordell prime $3\mid p-1$ and both 2 and 3 are below the least nonresidue. Hence after adjoining those two free classes **all prime factors of $p-1$ can be dropped**. These relations only remove coordinates already positive for the true Jacobi symbol. A nonresidue target still requires additional columns.

**Audit of the [direct extension](../AllColumns.md#removing-prime-coordinates-without-picking-a-negative-orientation).** The direct column for $q\equiv3\bmod4$ does remove the need to adjoin 3, since $b=(p-1)/q$ is a multiple of 4 and $p+b-1=(q+1)b$. For $q\equiv-1\bmod4k$ and $b=(p-k)/q>k$, the identity $p+b-k=(q+1)b$ makes $kb$ divide the direct row at $0<b-k<p$. Thus $\nu(kb)+\nu(k)=\nu(b)$ with $k<N$. If $b\le k$ its coordinates are free. I checked both row types, the harmonic-sum count and the Type II hit $19\mid14401+4\cdot5$. At this example 41 cancels between the two direct columns, but can also be eliminated independently with $k=10$ since $14401-10=41\cdot351$ and $41\equiv1\bmod40$. The generator returned both reciprocal cells $(1,351)$ at 35 and $(1,14391)$ at 1439.
