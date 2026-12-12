# Review of the proper cofactor splits

December 12, 2026 UTC. I found no gap in [Crossing.md](../Crossing.md),
[Crossing.lean](../../ESC/Crossing.lean) or
[crossing.py](../../scripts/crossing.py) at SHA-256 prefixes
`9e10041eaddc`, `0e9d64915213` and `e713bbbb6a9c`, respectively.
I reran Lean 4.36.0 and checked that `paired`, `rigid` and `progression`
depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Shared auxiliary index

From \(p+X=BY\), \(B+1=4kX\) and \(p+D=4kV\) one obtains
\(D-(X+Y)=4k(V-XY)\). The positive upper bounds put the absolute
difference strictly below \(4k\), so equality follows even at the
endpoints. For the reverse construction the identities
\(D+(p+XY)=(4k+1)XY\) and \(B+(X+1)=(4k+1)X\) suffice for
the claimed divisibilities. The hypotheses on proper factors are
needed for interpreting the resulting identities as splits. In the
displayed construction \(q\) is odd, \(q<X<B\), \(q<D\) and
\(p>XY\) since \(k\ge1\), \(X,Y\ge2\). Also \(q\mid Y-1\).
Thus both targets have least source \(u=q-1\) and \(p\equiv1\pmod q\).

The progression has \(\gcd(163249,297360)=1\) and constant residue 289
modulo 840. At the first prime, I checked all divisors at each of
\(U=2,59,236\). The only positive tests there are the Type II divisor
40827 at 59 and the Type I divisor 63 at 236. Neither the original
miss nor the failure at four offsets is asserted for the entire
Dirichlet progression.

## The cutoffs and the case k = 1

For a proper split \(D\equiv3\pmod4\) is composite, so \(D\ge15\),
and \(q<U\) gives \(U\ge4\). In Type I the minimum at fixed \(D\)
is \(11D-4\). In Type II the minimum at fixed \(k\) is \(32k-6\).
Both include equality, agreeing with the endpoints of the Python
loops. A nontrivial divisor of \(\gcd(D,U+1)\) smaller than \(U\)
exists exactly when this gcd is greater than 1 and either smaller
than \(U\) or composite. Equality with \(U\) is impossible by
coprimality. This validates the restriction to factors dividing
\((p-1)/4\).

For \(k=1\) the identity \(4p+1=(4U-1)(4h-1)\) is reversible. If
\(p\equiv1\pmod{12}\), then 3 cannot divide either factor. Removing
any prime \(\ell\equiv3\pmod4\) leaves a cofactor \(D\equiv3\pmod4\)
which is composite under the multiplicity condition. Its least prime
factor \(q\ge5\) satisfies \(4q<q^2\le D\), hence \(q<U\). The
removed prime is at least 7, giving \(h>1\) and \(U<p\). I independently
checked the equivalence for all 2,374 primes congruent to 1 modulo 12
below \(10^5\) by enumerating divisors of \(4p+1\). Both sides held in
651 cases.

## Independent scan

I reran the script and separately used a C++ sieve to factor each
\(p+U\) directly, iterating \(1\le U\le\lfloor(p+2)/7\rfloor\)
until the required successes or exhaustion. I enumerated all
\(D\mid p+U\), \(D<p+U\), and all \(q\mid D\) satisfying
\(1<q<\min(D,U)\). The restricted test used \(q\mid(p-1)/4\)
directly. I tested the four initial offsets by opposite residues of
divisors of \(p(p+t)/4\) modulo \(t\).

* There were 20,513 primes in the six classes below \(10^7\).
  Only 3529, 5569 and 92401 lacked a split, with first successful
  offsets 7, 7 and 11.
* All 1,732 four-offset survivors had a split. The sole miss under the
  restriction was 14401. Exhausting its full range gave exactly one
  tuple \((U,D,q,u)=(43,3611,23,20)\). Here \(D=23\cdot157\),
  \(p+U=4D\), \(D+1=4\cdot43\cdot21\), and \(23\nmid3600\).
* Exhausting 131041 gave a first hit at \(U=13,D=259,q=7\) on both
  branches. At 241921 the first Type II and Type I targets are
  respectively \((17,40323,3)\) and \((26,87,3)\).

I compared [Dahan's factor identity](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L259)
and [Pasky's paired-shift memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/PAIRED_SHIFT_EXTRACTION.md).
The extra factor restriction and finite coverage here give no
universal existence conclusion.
