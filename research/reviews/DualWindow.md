# Review of dual character windows and a finite classification

December 13, 2026 UTC. I checked [the Lean module](../../ESC/DualWindow.lean), SHA-256 prefix `4ab88e011d46`. All seven theorems pass. The classification below is an additional argument on paper with an exhaustive Python computation. **Only eleven offsets can satisfy the common cover hypotheses.** This limits the proposed sufficient criterion, with no such bound on actual solutions.

## Audit

I reran Lean 4.36.0 with `#print axioms` for every theorem. All seven use only `propext`, `Classical.choice` and `Quot.sound`.

* `direct` needs $p>0$, the row equation and a window. Its second branch uses $rx+py$ because $r(x+4Gqy)=rx+py+ty$. In `reciprocal` the same expression is $rx+y+pty$, giving the opposite pair $rx,y$. A common Jacobi sign assumption is unnecessary for either construction.
* `direct_iff` assumes prime $p\equiv1\bmod8$, $0<t<p$, the direct factorization and a cover. The prime divisor given by [nonresidue_factor](../../ESC/Character.lean) lies in the prescribed denominator, which is below $p$. Sign transfer takes it out of $G$. The direct conclusion concerns the full offset, allowing the extra factor $p$.
* `reciprocal_iff` assumes prime $p\equiv1\bmod4$, $t\equiv3\bmod4$, the reciprocal factorization and a cover. Here $t<p$ is unnecessary. Opposite signs follow because $J(-1\mid t)=-1$ and both divisors are units. The result uses [Unitary.Opposite](../../ESC/Unitary.lean) with the product condition.
* `both` combines the hypotheses. A divisor of $HT$ can always be split into factors dividing $H,T$, even if they have common primes. The product sign forces a negative factor. `cover31` covers all 15 negative classes. With $p>31$ prime, $p\equiv9\bmod40$ supplies both equalities and $p\equiv1\bmod8$ for `both31`.

## Control

Trial factorization gives $p=67369$ prime, $H=1685=5\cdot337$ and $T=52211=109\cdot479$. Only 337 among these four prime factors has negative symbol. No two divisors of $10H$ are opposite modulo 31. With $q=337$, the second window uses $(x,y)=(5,1)$ giving $25+p=31\cdot2174$. No two divisors of $10T$ are opposite. For $t=3,7,11,15,19,23,27$ put $B=p(p+t)/4$. I enumerated the $9,45,81,27,27,729,81$ divisors of $B^2$, respectively. None is $-B$ modulo the corresponding $t$, which excludes all these direct offsets even at composite $t$. The reciprocal row at 23 **does** have $1+114=5\cdot23$ with $114\mid387372$. This control does not isolate 31 from all earlier successes.

## Classification of possible common covers

Take $t\equiv3\bmod4$ and seek a positive $G$ with `Cover t G` for which the two factorizations in `both` can hold at some allowed prime. Subtracting the second row equation from $t$ times the first gives
$$4G\mid t^2-1.$$
Let $G_*$ be the largest divisor of $(t^2-1)/4$ supported on primes with Jacobi symbol $+1$ modulo $t$. Necessarily $G\mid G_*$. Conversely every divisor $G$ of $G_*$ allows both factorizations at infinitely many primes by Dirichlet's theorem. Indeed impose $p\equiv-t\bmod4G$, $p\equiv1\bmod8$. The first residue is a unit, and if $G$ is even the positive symbol of 2 demands $t\equiv7\bmod8$. These prescriptions are therefore compatible.

The cover property is upward closed among divisors of $G_*$. On replacing $G$ by $Gd$ retain $x,y$ in the first branch and use $dx,y$ in the second. Hence it suffices to screen $G_*$. The resulting list is exact. Each row includes every $G$ such that $G_{\min}\mid G\mid G_*$, and no others.

| $t$ | $G_{\min}$ | $G_*$ |
|---:|---:|---:|
| 3 | 1 | 1 |
| 7 | 2 | 4 |
| 11 | 15 | 15 |
| 15 | 2 | 8 |
| 23 | 12 | 12 |
| 31 | 10 | 80 |
| 35 | 153 | 153 |
| 39 | 20 | 20 |
| 71 | 60 | 180 |
| 79 | 260 | 520 |
| 111 | 140 | 280 |

### Why the scan terminates

Let $A=\{x/y\bmod t:xy\mid G\}$. Prime exponents of these ratios independently range from $-j$ to $j$ at each prime power $\ell^j\parallel G$, so $A=A^{-1}$ and $|A|\le\tau(G^2)$. With all factors positive in character, a window reaches exactly the classes
$$-A\ \cup\ -(4G)^{-1}A.$$
Every one is negative. Multiplication by $-1$ exchanges signs among the units even at composite $t$. Consequently a cover requires
$$\varphi(t)\le 4\tau(G^2).$$

The coprimality of $G,t$ gives the elementary bound
$$
\left(\tau(G^2)\frac{t}{\varphi(t)}\right)^3\le D G t^{1/30},
\qquad D=\frac{9^3}{16}\frac{5^3}{9}\prod_{\ell=5,7,11,13,17,19,23}\frac{27}{\ell}<180000.
$$
Indeed for $\ell^j\parallel G$ the local cost after division by $G$ is $(2j+1)^3/\ell^j$. Its maximum over $j\ge0$ occurs at 4 for 2, at 2 for 3, at 1 for primes from 5 through 23, and at 0 from 29 onwards. This follows by taking consecutive ratios. For $\ell\mid t$ instead, the cost is at most $(\ell/(\ell-1))^3/\ell^{1/30}$. At primes through 23 even the numerator alone is within the previous maximum. At 29 and above use $29^{90}<29\cdot28^{90}$ and monotonicity. Combining with $G<t^2/4$ gives $t^{29/30}<16D$. Since $(16\cdot180000)^{30}<5000000^{29}$, every possible $t$ is below five million.

### Reproduction outside Lean

Split $(t^2-1)/4$ into its coprime consecutive factors $(t-1)/2,(t+1)/2$. For an odd prime in the first, reciprocity gives positive character exactly at primes $1\bmod4$. In the second every odd prime is positive. The supplement for 2 supplies the remaining test. The sieve below stores any prime divisor of a composite, which suffices for exact factorization. Multiplying both reached sets by $-4G$ gives the union in the code.

~~~python
from math import isqrt, prod
N = 5_000_000
s = [0]*(N+1)
for p in range(2,isqrt(N)+1):
    if not s[p]:
        s[p*p::p] = [p]*((N-p*p)//p+1)
def factors(n):
    while n>1:
        p = s[n] or n
        j = 0
        while n%p==0:
            j += 1
            n //= p
        yield p,j
def cover(t):
    F = [(p,j) for p,j in factors((t-1)//2) if p%4==1]
    F += [(p,j) for p,j in factors((t+1)//2) if p!=2 or t%8==7]
    phi = prod((p-1)*p**(j-1) for p,j in factors(t))
    if 4*prod(2*j+1 for p,j in F) < phi:
        return
    G = prod(p**j for p,j in F)
    A = {1}
    for p,j in F:
        powers = [pow(p,i,t) for i in range(-j,j+1)]
        A = {a*b%t for a in A for b in powers}
    if 2*len(A|{4*G*a%t for a in A})==phi:
        return G

from sympy import divisors, jacobi_symbol
for t in range(3,N,4):
    g = cover(t)
    if not g:
        continue
    negative = [q for q in range(t) if jacobi_symbol(q,t)==-1]
    good = []
    for d in divisors(g):
        if any(d%e==0 for e in good):
            continue
        ds = divisors(d)
        if all(any((q*x+y)%t==0 or (x+4*d*q*y)%t==0
                   for x in ds for y in ds if d%(x*y)==0) for q in negative):
            good.append(d)
    print(t,good,g)
~~~

The second stage checks the original window directly for divisibility-minimal covers using SymPy's increasing list of divisors. It returns a singleton for each surviving $t$. The finite obstruction applies to a **shared** $G$ and coverage of **every** negative residue. Distinct multipliers in the two rows, or a proof that only a restricted set of residues can arise, escape this classification. No growth estimate for the exceptional set of Erdős–Straus is needed.

I refreshed [arXiv](https://arxiv.org/abs/2611.14167v2), [OpenAI's December release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), [Hughes](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984), [Pasky](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/Z62_INVERSE.md), GitHub Lean and notebook listings. The additional OpenAlex query was rate limited. None of these sources supplies an assumption for the classification.
