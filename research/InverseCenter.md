# Complementary factors force a pair at 31

[InverseCenter.lean](../ESC/InverseCenter.lean) · [Remainder pair](RemainderPair.md) · [Earlier local root test at 11](SmallRoot.md)

For $p\equiv9\bmod40$, put
$$
H=(p+31)/40,\qquad T=(31p+1)/40=31H-24.
$$
Thus the direct and reciprocal divisor rows are $10H$ and $10T$. In particular both contain 2 and 5. At the reciprocal row the following is **exact in Lean**, including repeated factors.
$$
\exists\,a,b,d>0:\ 31\mid a+b,\quad 4dab=31p+1
\quad\Longleftrightarrow\quad
\exists\,q\mid T:\ q^{15}\equiv-1\bmod31 .
$$

For a prime $p$ the right side therefore implies $\operatorname{Sol}(p)$ by **solve**. The divisor $q$ can be composite. Equivalently one needs any prime factor of $T$ that is a quadratic nonresidue modulo 31. This criterion works even when the direct test at the same offset has failed. It requires neither GRH nor a prior solution.

## Why a single factor suffices

Write $T=qr$. Modulo 31 the partner is $r=7/q$. Either $q$ or $r$ belongs to one of the following eight classes. The table gives $x,y$ with $xy\mid10$ and $zx+y\equiv0\bmod31$.

| $z$ | 3 | 6 | 13 | 15 | 21 | 26 | 29 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $x$ | 10 | 5 | 2 | 2 | 1 | 1 | 1 | 1 |
| $y$ | 1 | 1 | 5 | 1 | 10 | 5 | 2 | 1 |

The involution $z\mapsto7/z$ on the 15 nonresidues has seven two-element orbits and a fixed point at 21. The table uses one entry per orbit. Thus $a=zx$, $b=y$, $d=(10/(xy))(T/z)$ work without factoring the complementary integer. After cancelling $\gcd(a,b)$ and absorbing its square in $d$, the shared intermediate fraction has numerator $a^{-1}\bmod31$ for the reduced $a$. Conversely a successful pair is opposite modulo 31, so one of $a,b$ has negative character there. Removing the part supported by the explicit factor 10 preserves its sign since 2 and 5 are squares. **exact** formalizes both implications with finite decisions over 31 residues. All nine theorems, including the private arithmetic checks, use only standard Lean axioms.

## Why the two rows behave differently

The following extension is on paper. For a prime $m\equiv3\bmod4$, write a divisor row as $G T$ with $m\nmid T$ and all prime factors of $G$ squares modulo $m$. Let $S$ be the nonzero square classes and
$$
R=\{x/y\bmod m:x,y\mid G\}\subseteq S .
$$
Given a negative factor $q\mid T$, one may try $q$ or its complement $T/q$. The first works if $-q\in R$. The second works if $-q\in T R$ since $R=R^{-1}$. Thus $R\cup TR=S$ guarantees success for every negative factor, and the converse necessity of a negative factor follows as above. This condition is exact for covering every possible negative residue by these two choices. Additional factors can still rescue a particular miss.

At $m=31$, $G=10$ one gets $R=\{1,2,5,10,16,18,19,25,28\}$. Multiplication by $T\equiv7$ covers the missing six. For the direct row the corresponding multiplier is $H\equiv7p$. The multipliers covering all six are $4,7,8,9,14,20$. Consequently at $p\bmod31$ in $\{1,2,5,10,19,25\}$, failure of both tests forces **every prime factor of $H$ and of $31H-24$** to be a square modulo 31. This is a restriction on two actual integers. It does not follow from counting signs separately.

In the full progression $p\equiv9\bmod40$ the reciprocal test at 31 succeeds at relative density one among primes. Indeed fix finitely many nonresidue primes $\ell>5$ modulo 31. Avoiding each $\ell\mid T$ excludes one unit class at that prime. By the prime number theorem in arithmetic progressions the upper relative density of failures is at most $\prod_\ell(1-1/(\ell-1))$, tending to zero by divergence of reciprocal primes in fixed reduced progressions. In each of the six additional classes above the joint failure bound uses $1-2/(\ell-1)$ since $\ell\nmid24$. These fixed-modulus limits supply no pointwise guarantee.

## Two controls

The following independent calculation uses all direct marks through 31 and reciprocal marks through 27. Both primes miss all of them. At $2451289$, $T=457\cdot4157$, whose residues are 23 and 3. Switching to $4157$ gives $a=41570$, $b=1$ and $d=457$. At $29588329$, $T=5\cdot4586191$ has only square prime classes. Thus even these simultaneous early misses do not force success at 31. These are finite computations outside Lean, with no assumption of complete **QuickII** failure.

~~~python
from sympy import divisors, factorint, isprime

for p in (2451289, 29588329):
    assert isprime(p) and p % 40 == 9
    for m in range(3, 32, 4):
        X, K = (p+m)//4, (p*m+1)//4
        assert all((p+4*r) % m for r in divisors(X*X))
        U = {d % m for d in divisors(K)}
        assert bool(U & {-d % m for d in U}) == (m == 31 and p == 2451289)
    print(factorint((31*p+1)//40))
~~~

## Comparisons

The refresh included [OpenAI/math PR 8](https://github.com/openai/math/pull/8), [deterministic subset residues](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/DeterministicSubsetResidues.lean), [arithmetic tensor geometry](https://github.com/shuiyue-cmyk/arithmetic-tensor-geometry/tree/3096678bc09dfa600422d7fc1aa26902a47c7e4a), [Hughes's Type II involution](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean), [Pasky's inverse notes](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/Z62_INVERSE.md), [Adeel's witness proofs](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d2fe44b53c12ea873405bd09d04607cc163ca8a/optimality/Xi5/NonResWitness.lean), [a solver notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and [Trybushnyi's exceptional-set estimate](https://arxiv.org/abs/2611.14167v2). The local argument uses the exact involution of two integer factors. No spectral or external covering theorem enters the proof.
