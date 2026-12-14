# Directed splitting and the first shortening

The criterion and forward construction are [proved in Lean](../ESC/Directed.lean). The recurrence and computations below are on paper and in Python. This extends [Refinement](Refinement.md). For an initial failure, the missing statement is that at some later stage one of two quotients below is an available prime.

## A directed normal form

Write $S(L)$ for the condition $r-1\mid L$ for every prime $r\mid L$. This is the [Novák–Carmichael criterion](https://arxiv.org/abs/1706.07343). Use the forward rule
$$
  (ak) \longrightarrow ((a+1)k,\ a(a+1)k),
$$
where a denominator stands for its reciprocal and $a,k>0$.

**Theorem.** Every divisor $n\mid L$ can split to $L/n$ copies of $L$ using forward rules alone if and only if $S(L)$.

If $n<L$, take the least prime $r\mid L/n$. Then $r-1$ is coprime to $L/n$, so $S(L)$ gives $r-1\mid n$. Split with $a=r-1$. Both children $rn/(r-1),rn$ are strictly larger divisors of $L$. Induction on $L/n$ finishes. Conversely, take $n=L/r$ for a prime $r\mid L$. The second child of the first split must itself split into a positive integral number $r/(a+1)$ of copies of $L$. Thus $a=r-1\mid n$.

Any equal-sum lists therefore have a common refinement reached by forward splits on both sides, with no intermediate reversals. Use $L=\operatorname{lcm}(1,\ldots,N)$ where $N$ is the largest denominator on either list. This directed result need not be economical in the number of live terms.

## An exact first change

Start at a prime $p\ge 5$ with $L=pF$ satisfying $S(L)$. One canonical initial $L$ is the least such multiple of $p$. Repeatedly adjoin $r-1$ by lcm for all prime factors $r$ until stable. This terminates since every intermediate divides $p!$, and each is forced to divide any candidate. Four copies of $p$ split to $4F$ copies of $L$. A group of $d$ copies coalesces into one term precisely when $d\mid L$, by the theorem and conservation of the sum.

**Success at a stage** means partitioning its equal copies into three groups that merge by reverse rules alone. Equivalently the three output denominators must divide the stage. Further splitting is allowed when advancing to a new stage.

Suppose $4F$ is **not** a sum of three positive divisors of $L$, repeats allowed. Choose a prime $q$ with $q-1\mid L$, allowing $q\mid L$. Then $S(qL)$. The enlarged stage shortens to three terms if and only if **old** divisors $u,v,w\mid L$ satisfy one of
$$
 q=\frac{u+v}{4F-w}\quad (w<4F),\qquad
 q=\frac{u+v+w}{4F}.
$$
Indeed the three group sizes at $qL$ sum to $4qF$. If all are multiples of $q$, dividing them by $q$ contradicts failure at the old stage. Exactly one size prime to $q$ is impossible modulo $q$. Two or three sizes prime to $q$ give the respective formulas, since every divisor of $qL$ prime to $q$ divides $L$. Conversely the group sizes are $u,v,qw$ or $u,v,w$, so the theorem supplies all the splits and merges.

In the first case set aside $w$ old copies. Split each remaining copy into $q$ equal pieces. Dividing $u$ by $q$ with remainder shows that **exactly one** old copy needs to be shared between the two new groups. Its remainder is nonzero, since otherwise both $u,v$ are multiples of $q$. In the second case keep each group contiguous in a row of the $4qF$ pieces. At most two old copies straddle group boundaries.

Repeating rounds that multiply by each prime $q$ with $q-1\mid L$ once, determined at the start of a round, eventually includes any prescribed denominator as a divisor. Indeed 2 occurs in every round, and induction on primes shows that $q-1$ eventually divides the stage, after which $q$ occurs in every round. Thus if a triple exists it either appears at the initial stage or has such a first change. Exhaustiveness alone gives no reason for either quotient to be an available prime.

## A success and a failed shortcut

At $p=1201,F=1200$ the old stage fails. Choose $u=60050,v=400,w=150$. The first quotient gives $q=13$, with $12\mid L$, and the triple is $312,9608,46839$. The one shared copy splits between the groups in counts 3 and 10.

At $p=3889,F=3888$ even the entire first round fails. Already after multiplying $L$ by $5\cdot13$ and then **again by 5**, the triple $975,350010,22750650$ appears. The corresponding group sizes are $5040144,14040,216$. Thus a single simultaneous round cannot be a universal argument.

These computations can be checked from the repository root with `PYTHONPATH=scripts python3` and [the full triple enumerator](../scripts/least_supplier.py).

~~~python
from math import isqrt, prod
from least_supplier import prime, triples

def divisors(n):
    return {s for d in range(1, isqrt(n) + 1) if n % d == 0
            for s in (d, n // d)}

def check(p):
    L = p * (p-1)
    assert prime(p) and all(L % (q - 1) == 0 for q in divisors(L) if prime(q))
    assert not any(all(L % a == 0 for a in t) for t in triples(p, 4))
    return L

L = check(1201)
u,v,w,q = 60050,400,150,13
assert all(L % a == 0 for a in (u,v,w,q-1))
assert q*(4*1200-w) == u+v and (u%q,v%q) == (3,10)
assert (q*L//u, L//w, q*L//v) == (312,9608,46839)
L = check(3889)
R = L * prod(d+1 for d in divisors(L) if prime(d+1))
T = list(triples(3889, 4))
assert len(T)==29 and not any(all(R % a == 0 for a in t) for t in T)
a = (975,350010,22750650)
assert a in T and tuple(d*c for d,c in zip(a,(5040144,14040,216))) == (325*L,)*3
~~~

The distinction from the [Pasky obstruction](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/DESCENT.md) is the unbounded number of live terms. The computations here concern the new directed stages. [Depth results](https://github.com/DiVitoTommaso/egyptian-fractions-depth), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [Lean searches](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64) and [Egyptian fraction notebooks](https://github.com/top400/egyptian-fractions-project/tree/d6e7417b741dd5dd6f6f2ceb6605bd9f24a9e689) supply no premises to this argument.

## The first negative prime and the two possible changes

This paper result restricts the [directed stages](Directed.md). Fix a prime $p\equiv1\bmod4$, write $\chi$ for the Legendre symbol modulo $p$, call a prime negative or positive according as $\chi$ is $-1$ or $+1$, and count negative prime factors of a stage $L=pF$ with multiplicity. Assume $p\nmid F$. A Type I triple in the stage requires **at least two** occurrences. A Type II triple requires **at least one**. In particular a stage with exactly one can only succeed through Type II. The location of the occurrences determines which of the two enlargement formulas is possible.

### Extracting the signs

For any triple supported on $L$, pass to its actual least common multiple $pH$. The three positive masses obtained by dividing $pH$ by the denominators have gcd one and sum $4H$. At least one denominator is divisible by $p$ by the cleared equation. Three multiples are impossible since their reciprocal sum is at most $3/p$. The masses therefore take one of two forms
$$
(pa,pv,A)\quad\text{or}\quad(pa,A,v).
$$
After removing the displayed factors of $p$, each of $a,v,A$ divides $H$. They are pairwise coprime. A common prime divisor of two divides $4H$, hence also the third mass, contradicting primitivity. Write $H=aAvd$.

In Type I, $4aAvd=p(a+v)+A$. Thus $4dav\equiv1\bmod p$. Also $s=4Aad-p$ satisfies $sv=pa+A$ and $s\mid 4a^2d+1$ by multiplying by $4ad$. As $s\equiv3\bmod4$, we have $(d/s)=-1$ in Jacobi notation. This equals $\chi(d)$ by reciprocity since $s\equiv-p\bmod4d$. The odd part gives equality by the two sign reversals, and for even $d$ the residues $s,-p$ agree modulo eight. Therefore
$$
\chi(d)=\chi(av)=-1 .
$$
The negative occurrences in $d$ and $av$ are counted separately in $H$, even if they are the same prime.

In Type II, $4aAvd=pa+A+v$. Put $s=4aAd-1$, so $sv=pa+A$. Then $\chi(Av)=\chi(s)=(p/s)=-(aA/s)=-(d/s)=-1$. Here $a,A,d$ are units modulo $s$, and $(d/s)=1$ follows from $s\equiv-1\bmod4d$ by reciprocity, including the factor two if present. This forces a negative occurrence in $Av$.

### Exact first negative step

Suppose the old closed stage $pF$ has no negative factors. Let $q$ be any negative prime with $q-1\mid pF$. Success at $qpF$ is equivalent to finding **old** positive factors $a,A,d,V$ such that
$$
aAdV\mid F,\qquad pa+A=qV(4aAd-1).
$$
In fact $q$ must divide exactly one of $A,v$ in Type II. Swap them to put $v=qV$. Conversely these factors give the denominators $AqVd,paqVd,paAd$, all divisors of the new stage. Thus only the first enlargement formula can work, with one old group kept whole. This rule still requires a compatible old factorization. The character test alone does not force the division.

If two distinct negative primes are available and a Type I triple appears on adjoining both, the negative factor in $d$ enters all denominators. The other enters exactly two, since it occurs in $av$. Thus **the same triple realizes either enlargement formula by changing the order** whenever both intermediate stages fail. For $p=2521$, take $F=65520=26(p-1)$. Both 11 and 17 are available and negative. Neither alone succeeds. The triple $(748,4004,42899857)$ works with both. Its gcd is 11, and only the middle denominator is prime to 17.

### Why a universal two-occurrence rule fails

At $p=51769$ the least closed multiple of $p$ already contains two negative primes, 89 and 179. Even allowing arbitrary additional powers of **all positive primes** cannot give a successful closed stage with just these two negative occurrences. The minimum is three for each type. For the [exact replay](../scripts/directed_signs.py), enumerate all 48 sorted solutions, compute the least closed multiple of each lcm by adjoining prime predecessors, then count negative occurrences. Every closed stage supporting that triple must contain this closure. This disproves a cap of two on the total number of negative occurrences. It makes no such claim for the number added after the initial closure.

### Source check

December 13 Chicago evening. [Kalmynin](https://arxiv.org/abs/1706.07343) supplies the predecessor context. [Practical numbers](https://arxiv.org/abs/2612.01830v1) and [sums of distinct divisors](https://arxiv.org/abs/2609.25446v1) concern different additive restrictions. OpenAlex returned [Liu's inverse divisor-sum work](https://doi.org/10.5281/zenodo.24885065). Its abstract concerns a prescribed first term and stabilizer quotient. The [Trybushnyi revision](https://arxiv.org/abs/2611.14167v2), [Pasky](https://github.com/pasky/erdos-straus/commit/89752005d0c30e3515dbe4e49887d30711f3cc20), [Lean range](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [AI catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/commit/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) and [notebook](https://github.com/top400/egyptian-fractions-project/commit/d6e7417b741dd5dd6f6f2ceb6605bd9f24a9e689) were checked for updates. No external code or new theorem is needed here. The Type I sign for $d$ already occurs in [Remaining](Remaining.md).
