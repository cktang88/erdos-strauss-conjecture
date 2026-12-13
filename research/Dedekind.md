# Pointwise counts in a growing reciprocal window

[Lean arithmetic](../ESC/Dedekind.lean) · [Prime cutoff](Encounter.md) · [OpenAI family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md)

**For each sufficiently large prime in the six Mordell classes we can force many coprime factorizations passing every size condition of the short reciprocal test. The fraction satisfying the missing sum congruence is at most a negative power of the input.** The count is on paper. Lean checks the arithmetic reduction and a hit without analytic assumptions. No positive lower bound on hits follows.

## The seed and its dependencies

Let $q$ be the least quadratic nonresidue modulo $p$. It is prime by multiplicativity and at least 11 by the Mordell classes. Under Dirichlet GRH, [Lamzouri–Li–Soundararajan, Corollary 1.1](https://arxiv.org/html/1309.3595v3#S1.Thmcorol1) gives $q<(\log p)^2$ for prime $p\ge5$. Their [Corollary 1.2](https://arxiv.org/html/1309.3595v3#S1.Thmcorol2) gives $(\varphi(M)\log M)^2$ for the least prime in a reduced class modulo $M>3$. The latter bound need not fit an offset cutoff when $M$ varies with the input. Unconditionally [Treviño, Theorem 3](https://arxiv.org/html/1412.3062v2#Thmtheorem3) gives $q\le p^{1/6}$ for $p\ge10^{4732}$.

The [OpenAI solution module](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179-L210) targets the zero statement for primitive Dirichlet characters. Passing to induced characters adds only finite Euler factors with zeros on the real-part-zero line. The [Dedekind statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L245-L262) concerns number fields in the open strip. Their [Chebotarev interface](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Chebotarev.lean#L7-L30) is qualitative for a fixed field. None of these declarations supplies the above numerical bounds by itself. I inspected the [Comparator configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json) and solution source without rebuilding the library. GRH stays explicit in the shorter-range deduction.

## The inverse rectangle

Fix $0<\varepsilon<1/4$. More generally use any negative prime $q\ge11$ and integer $N$ such that
$$p^{1/2+\varepsilon}\sqrt q\le N\le p/(20q),\qquad J=N/\sqrt q.$$
Take the integer pairs
$$N\le a\le 2N,\qquad
\frac p{5\sqrt q}\le v\le\frac p{4\sqrt q},\qquad
4qav\equiv1\pmod p,\qquad \gcd(a,v)=1.$$
Uniformly as $p$ grows their number is
$$\left(\frac{3}{10\pi^2}+o(1)\right)J.$$

Each gives $t=(4qav-1)/p\equiv3\pmod4$ with $4N\sqrt q/5-1/p\le t<2N\sqrt q$. All lie on the same progression $t\equiv-p^{-1}\pmod{4q}$. For the least seed the ceiling of the lower endpoint is admissible eventually since $q\le p^{1/6}$. It supplies a window through $O(p^{2/3+\varepsilon})$ unconditionally, or $O(p^{1/2+\varepsilon}\log^2 p)$ under GRH. These are asymptotic ranges.

Here $a<v$, $10qa\le p$ and $16qv^2\le p^2$. Put $K=qav$ and $D=qa^2$. [Box.candidate](../ESC/Dedekind.lean) proves
$$11t^2<p^2,\qquad 44r^2<p^2\quad(r\text{ prime},\ r\mid K),
\qquad D\mid K^2,\quad t^2<4D,\quad D<K.$$
The missing test $t\mid 4D+1$ is exactly $t\mid a+v$. Since each $t$ admits at most $\tau(K)=p^{o(1)}$ pairs, at least $Jp^{-o(1)}$ **distinct offsets** pass the size tests.

## Counting coprime pairs

Use Möbius inversion over common divisors $d$. Set $L=p^{\varepsilon/4}$. For $d\le L$ divide both coordinates by $d$. The resulting rectangle has target $(4qd^2)^{-1}\bmod p$ for the product. Its count is
$$\frac{J}{20d^2}+O(\sqrt p\log^2 p).$$
Indeed, complete both interval indicators by additive Fourier inversion. The zero frequencies give $(p-1)/p^2$ times the two integer lengths multiplied. Each other complete Kloosterman sum has magnitude at most $2\sqrt p$ by Weil, and the normalized Fourier coefficients have sum of absolute values $O(\log p)$ by the geometric series bound. See [Shparlinski, Modular Hyperbolas](https://arxiv.org/html/1103.2879v4) for the exponential sum method. Since $L\sqrt p\log^2p=o(J)$, this part contributes $J/(20\zeta(2))+o(J)$.

For $L<d\le J/L$, write $t=t_0+4qj$, $0<t_0<4q$. Then $0\le j<J$ and $av=(pt_0+1)/(4q)+pj$. Divisibility by $d^2$ fixes one class of $j$ modulo $d^2$. Each $j$ has at most $p^{o(1)}$ representations by the divisor bound. Summing $(1+J/d^2)p^{o(1)}$ gives $O((J/L)p^{o(1)})=o(J)$.

For $d>J/L$ put $a=dx$, $v=dy$. Then $x<2L\sqrt q$, $y<Lp/(4N)$ and $4qxyd^2\equiv1\pmod p$. For each pair at most two $d$ work since $d\le a<p$. This tail costs $O(L^2p\sqrt q/N)=O(JL^2p^{-2\varepsilon})=o(J)$. Both tail bounds count with multiplicity over $d$, as required.

## Why size passes rarely convert

For a hit put $u=(a+v)/t$. The equation gives
$$(4qua-p)(4quv-p)=p^2+4qu^2.$$
[Box.encode](../ESC/Dedekind.lean) checks $qau\le p$ and divisibility by the first factor in the sense that $4qua-p$ divides the right side. Thus $1\le u\le p/(qN)$, and for each $u$ a positive divisor fixes $a$ and its complement fixes $v$. Each integer being factored is polynomial in $p$. Hence the number of hits is at most $p^{1+o(1)}/(qN)$, a fraction at most
$$\frac{p^{1+o(1)}}{\sqrt q\,N^2}\le p^{-2\varepsilon+o(1)}.$$
This counts hits from the prescribed pairs. A miss does not preclude a different witness at the same offset. A more targeted next test is to vary $u$ and force a divisor $s\equiv-p\pmod{4qu}$ of $p^2+4qu^2$ in the interval given by $a$, with the complementary factor giving the required $v$.

The following finite checks use the top scale, without imposing the asymptotic lower bound. The first example has 17 pairs, 14 offsets and one hit, checked as **example_hit**. The second has 7,062 pairs and 5,779 offsets without a hit. Both primes are solvable.

~~~python
from math import gcd
for p,q in [(534601,13), (729242089,29)]:
    N = p//(20*q)
    rows, hits, pairs = set(), [], 0
    for a in range(N,2*N+1):
        v = pow(4*q*a,-1,p)
        if 16*q*v*v <= p*p <= 25*q*v*v and gcd(a,v) == 1:
            t = (4*q*a*v-1)//p
            pairs += 1
            rows.add(t)
            if (a+v)%t == 0:
                hits.append((a,v,t))
    print(p,pairs,len(rows),hits)
~~~

The December 12 Chicago scan also checked [Alpöge](https://alpo.ge/), [community RH](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e), [Murakami's conditional Type II depth](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c), [Adeel's latest revision](https://github.com/Adeel-19U/erdos-straus-lean/tree/458825f5ba4b2e49dffd6f73a727881cb69e3c6e) and [finite notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). Our window concerns a reciprocal Type I construction. Murakami's Type II modulus avoidance has different quantifiers.
