# Review of the two negative-prime cutoffs

December 12, 2026 UTC. I found no gap in [Prefix.md](../Prefix.md) at
SHA-256 prefix `b9715247b7c8`. The numerical claims are outside Lean.
I checked their relation to [Negative.lean](../../ESC/Negative.lean)
and reran the embedded Python.

## Criterion and signs

For \(m=B/q\) write \(m=uvc\). Then \(R=mu/v=u^2c\) divides \(m^2\)
and \(R+B=(m/v)(u+qv)\). Conversely, with \(g=\gcd(m,R)\), put
\(u=R/g\), \(v=m/g\). The relation \(R\mid m^2\) implies
\(u\mid gv^2\), whence \(u\mid g\). Thus \(uv\mid m\).
On the fixed row \(0<t<p\) gives \(\gcd(t,B)=1\), and on the
reciprocal row this follows directly from \(4B=pt+1\). Cancellation
of \(g\) in \(R+B=g(u+qv)\) is valid in both cases.

In fact the character checks are automatic with the supplied negative
primes. For every \(n\mid B\), the fixed row gives
\(J(n,p)=J(n,t)\) by \(4n\mid p+t\) and
[sign transfer](../../ESC/Remaining.lean). On the reciprocal row,
\(4n\mid pt+1\) implies \(J(n,pt)=1\) by the same reciprocity
calculation, so again \(J(n,p)=J(n,t)\).
The opposite pair \(u,qv\) gives
\(J(quv,t)=J(-1,t)=-1\) since \(t\equiv3\pmod4\). Hence
\(J(uv,p)=1\). On the reciprocal row \(4B\equiv1\pmod p\)
then forces \(J(c,p)=-1\). Thus the arithmetic criterion tests all
the signs required by the two definitions for the primes under review.

## Independent enumeration

I used [the repository sieve](../../scripts/probe.py) to enumerate
the six classes. For each prime I found both prime nonresidues and
factored each supply integer separately. Instead of generating
progressions I iterated through all positive \(t\equiv3\pmod4\)
below each cutoff, imposing the natural limits of each row, and tested
\(q\mid B\) directly. I then iterated through \(v\mid m\),
\(u\mid m/v\) and checked the congruence and signs.

* 5209 was the 14th eligible prime and the first miss for \(4d\).
  Below 44 the fixed candidates \((t,q)\) were \((27,11),(27,17),(35,19)\).
  The sole reciprocal candidate was \((31,11)\). Each row's lists for
  \(m^2\) total 27 divisors.
* 1449001 was the 3,340th and the first miss for \(4d^2\).
  The supply set matched exactly. Apart from \(q=13\), the fixed
  candidates below 676 were \((383,131),(495,443)\), and the sole
  reciprocal candidate was \((275,131)\). The 15 and 14 candidates
  give respectively 609 and 912 square divisors. I found no fixed
  success below \(p\) using only supplied primes.
* Both first later offsets per row and all printed witnesses check.
  The witnesses at a given offset need not be unique. My traversal at
  1449001 found \((1175,13,1162,1,24)\) on the fixed row, alongside
  the reported \((1175,13,83,84,4)\). At this prime I also verified
  both alternative negative-prime hits and \(83\mid3+13p\).
  The earlier union permits \(p\) among the divisor factors, making
  its hit at 83 compatible with the new misses.

[Newton's work](https://doi.org/10.5281/zenodo.23760689) and
[Liu's fixed-denominator analysis](https://doi.org/10.5281/zenodo.24885066)
concern related ratio criteria. The
[small-modulus experiment](https://github.com/Aditya-Origin/erdos-straus-qmin/tree/eeb44f691199aab8ec5b2911f54087e3f270b0b6)
uses an unrestricted divisor of \(B^2\). Here the prescribed prime
removes two occurrences from the square being factored. The reported
failures use the same \(d\) for every prime in the menu. They give
no obstruction to larger prime-dependent cutoffs.
