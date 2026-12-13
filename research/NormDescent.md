# A small negative coefficient from a shifted norm

[Lean](../ESC/NormDescent.lean) · [Two-class exclusions](reviews/SplitPrime.md) · [Target](NormDivisor.md)

Work at a Mordell prime $p>256$. Choose $p=x^2+2y^2$ with $x,y>0$. This is possible because $p\equiv1\bmod8$ splits in the Euclidean ring $\mathbb Z[\sqrt{-2}]$. Write $\chi$ for the quadratic character at $p$. Focus on **$x\equiv3,5\bmod8$**, equivalently $\chi(x)=-1$ by reciprocity, since $p\equiv2y^2\bmod x$ and $\gcd(x,y)=1$.

## A direct consequence on paper of no Type II solution

Choose $b=2,4,1$ when $p\bmod9=1,4,7$ respectively. Then $9\mid p+2b^2$. Put $n=(p+2b^2)/9$.

* At $b=1,2$, every prime divisor of $n$ is $1$ or $3\bmod8$. Otherwise a factor $7$ modulo 8, or a factor $5$ modulo 8 multiplied by 3, gives a divisor $z$ of $p+2b^2$ with $8\mid z+1$. This solves [Type II](TypeII.md) at $(u,a)=(2,1)$ for $b=1$, or [the norm test](GlobalII.md) at $(d,i)=(2,1)$ for $b=2$.
* At $b=4$, no divisor of $9n$ can be $15\bmod16$ by the norm test at $(d,i)=(2,2)$. Multiplication by $1,3,9$ excludes residues $15,5,7$ for every divisor of $n$. Thus if $n$ has any prime factors outside $H=\{1,3,9,11\}\bmod16$, all are $13\bmod16$. Their number with multiplicity is even since $n\bmod16\in H$, and at most two since $13^3\equiv5\bmod16$. In this case all remaining prime factors are $1\bmod16$, since multiplying one of the two 13 classes by any nonidentity class of $H$ is forbidden. In particular $p\equiv1\bmod16$.

It follows that $n=s^2+2t^2$ for some natural $s,t$ except when $b=4$ and the two factors in class 13 are distinct primes. Indeed odd primes in $H$ split and even exponents of inert primes are harmless. These existence arguments use Euclidean factorization on paper.

## The checked step

[NormDescent.supply](../ESC/NormDescent.lean) takes the two representations, $\chi(x)=-1$, and any $b>0$ with $16b^2<p$. It gives
$$
E=xt+ys,\qquad 4E<p,\qquad\chi(E)=-1.
$$
The size follows from $18E^2\le p(p+2b^2)$ by the norm product formula. Every odd prime $r\mid 3t+b$ has $p\equiv(3s)^2\bmod r$, so $\chi(3t+b)=1$ since $0<3t+b<p$ and $\chi(2)=1$. The key identity is
$$
6xE(3t+b)\equiv(x(3t+b)+3ys)^2\pmod p.
$$
This forces the claimed sign. Thus $E$ is a candidate for $d$ already at $u=1$. Its negative prime divisors are additional candidates. Lean checks this size and sign argument assuming the representations and sign of $x$, with only propext, Classical.choice and Quot.sound.

## Failure of unrestricted recombination on these coordinates

At $p=225289$, a [checked failure of the entire square class](SplitPrime.md), we have $(x,y)=(467,60)$ and $b=2$, $n=25033$ prime with $(s,t)=(65,102)$. Even allowing **all** products of primes in $x(xt+ys)|xt-ys|$, there are 124 negative candidates $d<p/4$ and no [norm hit](NormDivisor.md) for any admissible $u$. This finite test uses SymPy.

~~~python
from sympy import divisors, factorint
p = 225289
x,y,s,t = 467,60,65,102
ds = [1]
for q in factorint(x*(x*t+y*s)*abs(x*t-y*s)):
    ds = [d*q**k for d in ds for k in range(16) if 4*d*q**k < p]
ds = [d for d in ds if pow(d,p//2,p)==p-1]
assert len(ds)==124
assert all((z+p)%(4*d*u) for d in ds for u in range(1,p//(4*d)+1)
           for z in divisors(p*p+4*d*u*u))
~~~

This input has a Type II solution at $(d,i)=(2,4)$. The failure limits the construction even with the square class excluded. The next test would need to exploit the failure of class 2 away from these shifts or force a new coefficient outside this support.

## Sources checked December 13

The [arXiv exceptional-set update](https://arxiv.org/abs/2611.14167v2), [correlations of quadratic norms](https://arxiv.org/abs/2602.13058v1) and [almost all cubic surfaces](https://arxiv.org/abs/2611.33932v1) concern aggregate results. The last studies rational points. None of their abstracts gives the pointwise integral implication required here. I checked current GitHub results including [Adeel's CRT work](https://github.com/Adeel-19U/erdos-straus-lean/commit/91ef9392639e68c097af2cf242dca29322aa7443), [Murakami's depth release](https://github.com/planicrand/erdos-straus-depth-lean/commit/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8), [Pasky's project](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a) and [Tne-max's notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). These were metadata checks. The proof builds on [the local two-square argument](VariableForm.md) using a different quadratic ring.
