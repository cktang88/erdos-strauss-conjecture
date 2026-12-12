# Review of the prime-factor ratio criterion

December 12, 2026 UTC. I found no gap in [Ratio.md](../Ratio.md).
The equivalence allows primes of either character. The restricted scan
provides finite evidence only. I reviewed the written proof and reran
the numerical check separately from Lean.

## Fixed and moving denominators

For \(p/4<x<p/2\), the offset \(t=4x-p\) lies strictly between 0
and \(p\), is 3 modulo 4, and is coprime to \(px\) since \(x<p\).
For \(b=px\) and \(q\mid x\) prime, put \(c=b/q\).
The map \(u/v\mapsto u(c/v)\) identifies the ratio residues after
multiplication by \(c\) with the residues of divisors of \(c^2\).
For the reverse direction split any divisor of \(c^2\) into two
divisors of \(c\). Thus the prescribed target is exactly
\(D\equiv-b\pmod t\) with \(D\mid c^2\). The complementary factor
\(E=b^2/D\) has the same residue because \(b\) is a unit. The completed
denominators are \((D+b)/t,(E+b)/t\), consistent with
[the fixed-denominator identity](../../ESC/Completion.lean).

For an arbitrary completion let \(k=v_q(x)\). Since \(q\ne p\),
the exponents of \(q\) in \(D,E\) sum to \(2k\). Exponents at every
other prime automatically obey the required upper bounds. One factor
therefore divides \(c^2\) unless \(k=1\) and both exponents equal 1.
For \(k=1\), the latter happens exactly when both other denominators
are divisible by \(q\). In particular the criterion removes one
occurrence of \(q\) before squaring, including when \(q^2\mid x\).

If no prime of a completed \(x\) works, then \(x\) is squarefree and
divides both other denominators. Consequently \(D/x,E/x\) have product
\(p^2\). The equal-factor case would imply \(t\mid2px\), impossible.
In the other case \(D=x\) after interchanging factors, so \(t\mid p+1\).
With \(A=(p+1)/t\), \(h=(t+1)/4\), the replacement in the note
actually gives the explicit **Type II** triple
\[
 (Ah,ph,pAh).
\]
Indeed \(4Ah=p+A+1\). The offset \(A+1\) is less than \(p\)
even for the smallest allowed prime 5. The new factor pair is
\(ph,pA^2h\). For every prime \(q\mid A\),
\(ph\mid(pAh/q)^2\), even when \(q\mid h\).
The [smallest-denominator bound](../../ESC/Completion.lean) ensures
that some completed \(x\) in range exists whenever there is a solution.

## Character and scope

For odd \(q\mid x\), reciprocity and \(t\equiv-p\pmod q\) give
\(J(q,t)=J(-t,q)=J(q,p)\). For \(q=2\) one uses \(2\mid x\) so
\(t\equiv-p\pmod8\). The unit \(D/b\equiv-1\pmod t\) has negative
character. In Type II, \(p\mid y,w\) forces both exponents of \(p\)
in \(D,E\) to equal 1. The prime \(p\) then contributes sign 1,
as it also does whenever \(J(p,t)=1\). A prime of \(x\) contributing
a negative sign has unequal exponents in the two factors, hence works.

A consequence is that if a solvable prime has **no negative-prime hit**
in the entire range, every completion there is Type I with
\(J(x,p)=J(t,p)=J(p,t)=-1\). Write \(x=Cm\) with \(C\) the product
of the distinct negative primes in \(x\). Each occurs exactly once
and divides both other denominators, by the fixed criterion. Thus
\(C\mid\gcd(x,y,w)\), \(C\) has an odd number of prime factors, and
every prime of \(m\) has positive character. This necessary condition
does not supply any completion.

## Independent finite checks

I reran the Python in the note. Independently, for each prime from
[the six-class sieve](../../scripts/probe.py) below \(10^7\) I chose
the nonresidues with SymPy's prime iterator and Euler's criterion. At
each multiple of \(q\) I enumerated \(D=p^j d\) with \(0\le j\le2\)
and \(d\mid(x/q)^2\), testing \(t\mid D+px\). I reconstructed the
other two denominators using the complementary factor and checked the
cleared equation and the criterion for \(q\). There were 20,513 primes
and exactly the eight listed misses for the least nonresidue. Factoring
\(p+4di^2\) separately with SymPy gave the same eight first successful
\((q,x)\) choices. These are the corresponding values of \(D\) from
my traversal.

| Prime | Supplied prime | Denominator | Factor \(D\) |
|---:|---:|---:|---:|
| 3361 | 17 | 850 | 420125 |
| 5881 | 13 | 1482 | 38 |
| 21841 | 19 | 5472 | 589707 |
| 51769 | 41 | 12956 | 4089751 |
| 59929 | 31 | 15066 | 539361 |
| 67369 | 41 | 16851 | 411 |
| 210961 | 97 | 52768 | 108012032 |
| 1083289 | 97 | 270824 | 378067861 |

At 4729 the prime 1193 misses at its own denominator and the prime 11
works at 1210 with \(D=52019\). At 3361 the prime 11 misses everywhere,
while \(D=55\) for \(x=990,q=3\) gives exactly the displayed completion.
At 12721 all eight primes in [Supply](../Supply.md) miss in this range,
while \(q=13,x=3185\) works with \(D=89047\).

I checked the DataCite records for [Liu](https://doi.org/10.5281/zenodo.24885066),
[Newton](https://doi.org/10.5281/zenodo.23760689) and
[Kastoris](https://doi.org/10.5281/zenodo.24695010), along with the
[Hughes Lean development](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean).
The fixed-denominator and typical-prime results described there do not
establish universal coverage by the finite menu in this note.
