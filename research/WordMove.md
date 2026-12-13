# A prescribed terminal digit from seven factors

[Lean](../ESC/WordMove.lean) · [Common row](SquareRow.md) · [Signed divisor](ResidualMark.md)

**Checked result.** Let $p>44$, $p\bmod44\in\{13,17\}$ and $p+44=15F$. If $F$ has at least seven prime factors **counted with multiplicity** outside $\pm1\bmod11$, then the direct one-copy row succeeds at $q=11$ with $r=1$. Lean actually permits any seven such factors whose product divides $F$. The result is unconditional. For Mordell primes in these classes, 11 is the least nonresidue, since the small primes are squares and $p\bmod11\in\{2,6\}$. Here $15\mid p+44$ requires $p\equiv1\bmod5$.

## Why the word works

Seek a divisor $f\mid p+4q$ with $f+1=4qt$. Write $sf=p+4q$. The negative continued fraction $[s,t,4q]$ has numerator $p$ and denominator $f$ when $t\ge2$. This is the terminal-digit slice of [Pasky's Theorem 4.5](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/DEDEKIND_ES.md#L130-L155). The formula also works at $t=1$, outside the canonical interior words. Indeed $W=st-1$ gives
$$
p+s=4qW,\qquad s\mid4q+p,\qquad 0<s<p
$$
when $4q<p$. The checked denominators are $qW,pqt,pqtW$. Conversely, at $q=11$ and $r=1$ any direct one-copy row yields such a divisor. For $sf=p+44$, reduce modulo 44 to get $sf\equiv -s$, and cancel $s$ since $p$ is a unit there.

## Forcing the divisor

For a miss, every divisor $d\mid F$ avoids $35,43,29,41\bmod44$. These four classes give a divisor $43\bmod44$ by multiplication by one of $1,3,5,15$. Apply the same restriction to $F/d$, using $15d(F/d)\equiv p\bmod44$. Lean checks that $d$ must lie in the following set $S$.

| $p\bmod44$ | $S$ |
|---:|---|
| 13 | 1, 3, 7, 9, 13, 17, 19, 21, 23, 27, 37, 39 |
| 17 | 1, 3, 5, 7, 13, 15, 17, 19, 21, 25, 31, 39 |

Remove one selected occurrence of a factor of class $r$. Every remaining subproduct $x$ must satisfy **both** $x\in S$ and $rx\in S$ modulo 44, so replace $S$ by their intersection. The Lean kernel checks that neither starting set admits seven removals outside $\pm1\bmod11$. The induction uses actual divisibility at every step. The three public theorems passed the standard axiom check.

The hypothesis holds on infinitely many primes on paper by Dirichlet. For instance prescribe $p\equiv1\bmod840$, $p\equiv13\bmod44$ and $p\equiv-44\bmod47^7$. These classes are compatible and give a unit progression. In that example $s=47^7$ itself works. The general theorem permits mixed factors.

## Sharpness and what remains

Six factors can fail at actual primes. The following stronger description at exactly six is a finite check outside Lean. The only possible multisets of the six classes are those displayed, and all other factors must be $1\bmod44$.

| $p\bmod44$ | Six classes | Prime example | $F$ |
|---:|---|---:|---|
| 13 | 3, 3, 3, 3, 3, 17 | 169102441 | $3^5\cdot17\cdot2729$ |
| 17 | 3, 13, 15, 15, 15, 15 | 4685601738241 | $3\cdot13\cdot59^4\cdot661$ |

For the finite check, use the two sets above. In either surviving multiset the subproducts fill $S$ and only 1 stabilizes $S$ under multiplication. Thus no further nonidentity class can occur.

```python
from itertools import combinations_with_replacement
from sympy import isprime, divisors

for p, S in [(169102441, {1,3,7,9,13,17,19,21,23,27,37,39}),
             (4685601738241, {1,3,5,7,13,15,17,19,21,25,31,39})]:
    assert isprime(p) and p % 840 == 361
    assert all(d % 44 != 43 for d in divisors(p+44))
    assert {r for r in S if {r*x % 44 for x in S} == S} == {1}
    for rs in combinations_with_replacement(sorted(r for r in S if r%11 not in (1,10)), 6):
        P = {1}
        for r in rs:
            P |= {r*x % 44 for x in P}
        if P <= S:
            assert P == S
            print(p, rs)
```

For example the first obstruction is rescued by changing the terminal digit to $4\cdot11\cdot7$, since $169102441+308=49927\cdot3387$ and $3387+1=308\cdot11$. No theorem forces a replacement for every miss.

A different shortcut would require the least prime $q$ to divide the **denominator** of a negative-character word of length at most three, or of the [signed four-digit shape](ResidualMark.md). At $p=2521,q=11$ this fails. The 125 negative-character multiples $0<A<p$ of 11 all have length at least four. The only length-four words are $[115,3,2,5]$, $[77,2,3,7]$ and $[33,4,7,3]$. None has a 2 next to an even inner digit. This enumeration uses repeated replacement $(a,b)\mapsto(b,-a\bmod b)$ from $(p,A)$, recording $\lceil a/b\rceil$. A prescribed middle digit works there instead, $[2,44,29]$. These controls leave the full one-copy and two-copy disjunction open.

The refresh also checked [Adeel's Lean revision](https://github.com/Adeel-19U/erdos-straus-lean/commit/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Tne-max's notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb), the [AI research archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [exceptional-set update](https://arxiv.org/abs/2611.14167v2) and [OpenAI release](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). No external proof is imported.
