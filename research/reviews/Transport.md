# Internal review of fixed-offset transport

**December 12, 2026 UTC.** I found no gap in the [local proofs](../../ESC/Transport.lean) or the [reallocation argument](../Transport.md). The distinction between the Type II linear divisor and the eventual denominator offset matters at 815809. These results start from a specified factorization. They leave the [universal existence question](../Pointwise.md) open.

I ran Lean 4.36.0 on a copy of `ESC/Transport.lean` with SHA-256 `a249801fcbcf457bf45cf33fa0faccfeecc323863ad0ef80ce82bd5720d78731`, appending axiom queries for all nine public theorems. None required assumptions outside `propext`, `Classical.choice` and `Quot.sound`.

## Checking the implications

1. In `move`, the positive quantity $s+p$ ensures every displayed factor is positive. Since $t\mid s+p$ and $0<s<p$ with $p$ prime, $\gcd(s,t)=1$ even when $s$ is composite. Multiplying $acp+ub$ by $t$ and subtracting $c(atp+ur)$ leaves $u(tb-rc)$, justifying cancellation.
2. In `opposite`, put $w=uad$ and $x=w(rc)(tb)$. The product of $w(rc)^2$ and $w(tb)^2$ is exactly $x^2$. The former plus $x$ equals $wrc(rc+tb)$, giving a fixed-row hit at $j=(s+1)/4$. The transfer theorem then supplies a short hit. In `escape` the positive sign instead gives a divisor of a linear form congruent to $-1$ modulo the new product times 4. This supplies a dual-row hit and can change the fixed offset.
3. In `minimum`, a common residue from $r\mid u,t\mid a$ allows deletion of both factors. Positivity and minimality imply $rt\le1$. In particular a nontrivial divisor congruent to 1 on just one side is impossible. Every prime-factor chain on one side therefore has distinct residues, including repeated prime factors. The intersection with the other side is exactly $\{1\}$. The upper bound $\varphi(s)/2$ for the ambient support requires the additional sparsity hypothesis in the note.
4. In `pair_gap`, only the old pair must be coprime. A smaller positive product precludes $Ua=Au$, because equality implies $U\mid u$ and $A\mid a$. Consequently $|Ua-Au|$ is a positive multiple of $s$. This argument permits composite $s$. The local obstruction $\max(U,A)D<s$ uses that both replacement factors divide $D$. The inequality need not hold for arbitrary changes that reuse factors from the removed coordinates.

## Independent finite tests

I factored $x=(p+s)/4$ and enumerated $u\mid x$, $a\mid x/u$ with $s\mid ap+u$. This tests all pairs, including noncoprime ones. I also tested every divisor of each specified linear form for Type II.

| $p$ | $s$ | All $(u,a,D)$ in increasing product order |
|---:|---:|---|
| 815809 | 143 | $(6,1,33998),(2,191,534)$ |
| 12721 | 383 | $(1,14,234),(3,42,26),(28,9,13)$ |

At 815809 all 24 divisors of $191p+2$ miss $-1$ modulo 1528. At $(6,1)$ the Type II divisors are $143,455,815,12551$. The first gives $h=36,r=216$ with $216\mid36^2$ and $p+4r=143\cdot5711$. The corresponding fixed-row index is $1428$ and offset $5711$. Testing all divisors of $203988^2$ confirms there is **no fixed Type II hit at offset 143**.

At 12721 the old and new forms are $9p+28=13\cdot23\cdot383$ and $14p+1=3\cdot5\cdot31\cdot383$. Neither has a Type II divisor. The old pair has no decreasing move even when all allowed quadruples are considered. The smaller pair $(1,14)$ is the global minimum. Both primes miss offsets 3, 7, 11 and 15 and admit fixed Type II already at 19, so neither satisfies the full failure hypothesis.

The following Python check reproduces the enumerations with SymPy.

```python
from sympy import divisors, isprime
for p, s in [(815809, 143), (12721, 383)]:
    assert isprime(p)
    x = (p+s)//4
    pairs = [(u,a,x//u//a) for u in divisors(x) for a in divisors(x//u)
             if (a*p+u) % s == 0]
    print(p, sorted(pairs, key=lambda row: row[0]*row[1]))
    for U,A,D in pairs:
        print((U,A), [d for d in divisors(A*p+U) if (d+1) % (4*U*A) == 0])
        moves = [(r,t,b,c) for r in divisors(U) for t in divisors(A)
                 for b in divisors(D) for c in divisors(D//b)
                 if (r*c-t*b) % s == 0 and b*c < r*t]
        if (U,A) == (28,9):
            assert not moves
    for j in (3,7,11,15,19,s):
        X = (p+j)//4
        ds = divisors(X**2)
        print(j, any((4*d+1)%j == 0 for d in ds), any((X+d)%j == 0 for d in ds))
```

## Source comparison

I checked the referenced GitHub heads on December 12. [Dahan's distinct-classes lemma](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex#L514-L519) uses the same determinant under a uniform size bound and prime modulus. The [cross-shift archive](https://github.com/linsen69/erdos-straus-cross-shift/tree/988ce4e1df43a880c86da108c748172ec165fb52) explicitly permits a terminal miss. [Pasky's transport law](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/TRANSPORT_LAW.md) concerns a sign and a Ptolemy relation. The linked Adeel congruence file and Tne-max notebook were at the revisions cited in the note. No external code was needed to derive the checked implications.
