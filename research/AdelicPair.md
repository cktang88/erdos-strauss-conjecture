# A cyclic failure of matching the quotient to the gap

[Lean lemmas](../ESC/AdelicPair.lean) · [Exact remainder test](RemainderPair.md)

**Paper result.** Take any $k\ge3$. There are infinitely many ordinary primes $p$ in a Mordell class, each with $k$ pairs on a common list of indices, such that

* all the pairs share one index and all quotient sums $T_i=F_a+F_{b_i}+1$ are multiples of 4,
* the gaps $c_i=ab_i-r_a b_i-r_{b_i}a$ are distinct primes with $0<3c_i<a+b_i$,
* $v_{c_i}(T_j)=1$ exactly for $j=i+1$ cyclically, and is zero otherwise.

Thus $\prod 4c_i\mid\prod T_i$. Even the two matrices of valuations of $c_i$ and $T_i/4$ at **all gap primes** are identical after a cyclic column permutation. At each finite place at least $k-1$ of the $k$ pairs pass the local divisibility. For every proper subset of the gap primes a common pair passes that subset and all other places outside the gap primes. Yet there is **no match anywhere on the list**, including all other pairings of the same indices.

One may simultaneously exclude any preassigned finite menu of Type II dual congruences. The construction does not impose failure of the full QuickII search. Indeed we may insist the primes have a Type II solution elsewhere.

## What information has to stay paired

Write $T=F_a+F_b+1$ and $c=ab-r_a\cdot b-r_b\cdot a>0$. Assume $\gcd(a,b)=\gcd(p,abc)=1$. Then
$$
abT=p(a+b)+c,\qquad \gcd(c,T)=\gcd(c,a+b).
$$
Indeed $p(a+b)$ is a unit modulo $ab$, so the same holds for $c$. For every $n\mid c$, the identity gives $n\mid T$ iff $n\mid a+b$. Theorems `local_iff` and `common` check this, and `odd_iff` shows that for odd $c$ the full test reduces to
$$
4\mid T,\qquad c\mid a+b.
$$
Thus the odd-prime part of the quotient test is already available on the **same two indices** before consulting either quotient. This suggests filtering by the sums first. An unlabelled product of local divisibilities loses this inexpensive test. The remaining power of 2 still requires care for even $c$.

## Construction at one ordinary prime

Take $a=5$ and primes $c_i\equiv7\bmod8$ chosen below. Set $b_i=121c_i+5$. Impose
$$
p\equiv1\bmod16,\quad p\equiv4\bmod5,\quad
121p\equiv1\bmod b_i,\quad p\equiv1\bmod3,\quad p\equiv4\bmod7 .
$$
These are compatible since $b_i\equiv4\bmod8$, $5\nmid b_i$ and $121$ is a unit modulo $b_i$. They give $p\equiv529\bmod840$. The remainders are $r_a=4$ and $r_{b_i}=24c_i+1$ because $121(24c_i+1)=24b_i+1$. Hence the gaps are exactly $c_i$. Also
$$
5b_iT_i=(121c_i+10)p+c_i\equiv122c_i+10\equiv0\bmod16 .
$$
As $v_2(5b_i)=2$, every $T_i$ is divisible by 4. Consequently all the quotients $F_{b_i}$ are congruent modulo 4. Pairing two of them, or pairing 5 with itself, gives an odd quotient sum, so no extra pair can work.

Choose the $c_i$ to meet the following conditions. Subscripts are cyclic.

1. No $c_i$ divides any $b_j$. For fixed $i$ the residue of $c_{i+1}$ modulo $c_i$ is different from that of every other $c_j$.
2. The residue $-c_{i+1}/(121c_{i+1}+10)$ is defined and a nonzero square modulo $c_i$.

Then impose
$$
p\equiv\frac{c_i-c_{i+1}}{121c_{i+1}+10}\pmod{c_i^2}.
$$
The balance formula gives $5b_{i+1}T_{i+1}\equiv c_i\bmod c_i^2$. For $j\ne i+1$ the numerator of $5b_jT_j$ after multiplication by $121c_{i+1}+10$ is $10(c_j-c_{i+1})$ modulo $c_i$. This proves the exact cyclic claim.

### Selecting the primes

Start with $c_1$ sufficiently large. At each step take $c_{i+1}>121c_i+10$ by Dirichlet, choosing its residue $x\bmod c_i$ so that $-x/(121x+10)$ is a nonzero square. The fractional linear map is bijective on the projective line. Exclude the pole, $0,1$, the roots of $121x+5$, and the earlier $c_j$ residues. Taking $c_1>10k+200$ leaves a choice. At all $c_j$ with $j<i$ impose $c_{i+1}\equiv1\bmod c_j$. This cannot cause a collision with their already chosen successor or make $121c_{i+1}+5$ vanish there. Use the class 7 modulo 8 throughout.

For the last prime also impose $c_k\equiv1\bmod(121c_1+10)$. This modulus is odd and coprime to every previous prime. The condition $k\ge3$ gives $c_k\equiv1\bmod c_1$ as well. By reciprocity $(-c_1/c_k)=(c_k/c_1)=1$ and $((121c_1+10)/c_k)=1$ since $121c_1+10\equiv1\bmod4$. Thus the closing edge satisfies the square requirement. The earlier residues are distinct modulo $c_k$ by size.

Every prescribed class of $p$ is a unit square at each prime of its modulus. For the optional finite menu, extend this prescription to be a unit square at the combined modulus. This excludes the menu by the [dual square obstruction](PointwiseMoment.md#full-prime-equivalence-and-unit-squares). Impose $p\equiv-1$ at a fresh prime $3\bmod4$ to give a solution away from the menu. Dirichlet gives infinitely many inputs and we can take $p$ larger than all indices and gaps.

## Reproducible small cycle

Take $p=27388503994066058716849$, $(c_i)=(23,71,79)$ and $(b_i)=(2788,8596,9564)$. The construction's large lower bounds are unnecessary for this example. The following independent arithmetic check includes a Lucas primality certificate.

~~~python
from math import prod, isqrt
p = 27388503994066058716849
chain = [
    (p, 13, [2]*4 + [3]*2 + [29, 6558549807008155823]),
    (6558549807008155823, 5, [2, 73, 12433, 3613092095279]),
    (3613092095279, 7, [2, 17, 106267414567]),
    (106267414567, 3, [2, 3, 89, 8737, 22777]),
]
known = set()
for n, g, fs in reversed(chain):
    assert prod(fs) == n-1 and pow(g, n-1, n) == 1
    for r in fs:
        assert r in known or all(r % d for d in range(2, isqrt(r)+1))
        assert pow(g, (n-1)//r, n) != 1
    known.add(n)
assert p % 840 == 529
C = [23, 71, 79]
for j, c in enumerate(C):
    b = 121*c+5
    T = p//5+p//b+1
    assert c == 5*b-(p%5)*b-(p%b)*5 and T % 4 == 0
    for i, q in enumerate(C):
        assert (T % q == 0) == (j == (i+1)%3)
        assert T % (q*q) != 0
~~~

## Scope and sources

All five Lean lemmas use subsets of `propext`, `Classical.choice` and `Quot.sound`. The construction is on paper. It tests loss of common pair labels at the finite places. The actual labelled incidences detect the failure immediately. It gives no obstruction to an estimate using those incidences and the complete Type II exclusions.

The December 12 Chicago refresh included OpenAI's [arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L235-L269) and [adelic comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13949-L13973). Their shared labels and simultaneous test choices motivate retaining the incidence between the same two indices. No hypothesis of an arithmetic transport theorem is assumed here. I also checked arXiv, OpenAlex, [coefficient-space tensor complexity](https://arxiv.org/abs/2612.00999v1), [Pasky's archive](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Adeel's Lean revision](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Wang's AI collection](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) and [the notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420).
