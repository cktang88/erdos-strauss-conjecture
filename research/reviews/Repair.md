# Internal review of repairs at multiples

December 12, 2026 UTC. I found no mathematical gap in
[Repair.lean](../../ESC/Repair.lean) or [the accompanying note](../Repair.md).
I reran Lean 4.36.0 on source SHA-256
`bce599d215a7f51dd14022560da67022d30e5d9662a4cbc035c0043e06a67463`.
Axiom queries for all eleven public theorems returned subsets of
`propext`, `Classical.choice` and `Quot.sound`. The argument excluding
\(v\le4\) is a separate written deduction.

## Which conditions are independent?

* A source with \(0<t<m\) requires \((4i-1)y>pi\). With the stated
  coprimality one may pick \(d\) arbitrarily large in a single invertible
  class. Then \(m-id=(((4i-1)y-pi)d-1)/p>0\), so the construction gives
  genuinely unbounded \(m\). It promises no control of a prescribed multiplier.
  For Type I with \(x\le y\), the larger of the two prime-free denominators
  satisfies \(2/y\le1/x+1/y<4/p\). This gives \(3y>p\), and
  \(p\equiv1\pmod4\) prime ensures \(p\ne3\). Thus \(i=1\) works for
  that retained denominator.
* In the double case, \(jl<i(j+l)\) follows by substituting
  \(p/y=4-1/j-1/l\) into the source bound. Ordering gives \(j<2i\).
  For \(d=j-i>0\), \(ld<ij\) implies
  \(pwd<(4j-1)ij-jd=(4i-1)j^2\). The estimate on \(j^2/d\)
  uses \(1\le d<i\), including \(d=1\). At the cubic cutoff equality
  already precludes this alternative because \(w\ge1\). The quadratic
  cutoff gives only the stated implication. Indeed a generic
  [factor-row](../TwoShift.md) hit can lack the strict source inequality.
  The dual and factor tests at a fixed \(j\) are the same when
  \(cw=j^2\). Their **cutoffs** differ.
* The square test is the unrestricted second [window](../Windows.md)
  in different coordinates. Set \(K=(pe+1)/4\). The cleared equation for
  denominators \(x,y,pK\) is \(exy=K(x+y)\). Since \(\gcd(e,K)=1\),
  the conditions \(x+y=eb\) and \(xy=Kb\) follow. Taking the discriminant
  gives exactly the stated square test. Conversely the positive roots
  satisfy the same equation. To obtain the window explicitly write
  \(x=gr,y=gs\) with \(\gcd(r,s)=1\). Then \(egrs=K(r+s)\)
  forces \(rs\mid K\), and \(eg=(K/(rs))(r+s)\) forces \(e\mid r+s\).
  The reverse construction uses \(g=(K/(rs))((r+s)/e)\).
  For prime \(p\), if one of \(x,y\) were divisible by \(p\), the equation
  and \(4K=pe+1\) would force both to be divisible by \(p\). Multiplying
  the original identity by \(p\) would then give \(4\le3\). The construction
  therefore really has Type I at such primes. The sum coordinate \(v\)
  provides a separate way to order the same possibilities.

## The four small sums

Assume just \(p\equiv1\pmod{24}\) and the displayed square conditions
in the note. Put \(h=(e+1)/4\). Since \(e\mid p+v\), a dual hit at \(h\)
follows from any \(r\mid h^2\) with \(4r\equiv v\pmod e\).
For \(v=1,4\) choose \(r=h,1\), respectively. For \(v=2,3\) use
\[
 eD^2=(p+v)(ev-1).
\]

* For \(v=2\), both factors on the right are odd, so \(D^2\equiv1\pmod8\).
  Since \(e\equiv3\pmod4\), the right side is \(3\cdot5\equiv7\pmod8\).
  Thus \(2\mid h\).
* For \(v=3\), the right side is 2 modulo 3. Thus \(3\nmid D\) and
  \(e\equiv2\pmod3\), giving \(3\mid h\).

In both cases \(r=vh\) divides \(h^2\) and gives the desired congruence.
Consequently failure of Type II excludes all four values. The argument
does not guarantee any successful sum.

For a boundary check, \(p=483289\) is prime, congruent to 289 modulo 840
and misses the four initial offsets. It satisfies the square test with
\(v=5,e=311,b=D=1554\). No divisor of \(78^2=2^2\cdot3^2\cdot13^2\)
is 79 modulo 311, as the direct dual rescue at \(h=78\) would require.
There is a dual hit at \(h=r=8\). This example limits the same-index
argument only.

## Finite and source checks

I independently substituted the \(1201\) parameters in the source and
target equalities. Here \(jl/y=1\), \(j^2/w=64\), and enumerating
\(c\mid j^2\) at \(1\le j\le7\) gives no dual hit. I also enumerated
all primes \(p<500000\) congruent to 1 modulo 24, then every
\(e\mid p+v\) congruent to 3 modulo 4 for \(1\le v\le4\).
Using integer square roots of \((p+v)v-(p+v)/e\) gave respectively
28, 84, 21 and 17 successful tuples. All 150 passed both the dual
divisibility check above and the reconstructed three-term equation.

I refreshed arXiv, OpenAlex and GitHub searches for discriminants,
Lean developments and notebooks. The factorization appears in
[Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L259)
for primes 1 modulo 24. [Pasky's cap notes](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/notes/z84/CAP_TO_ZERO.md)
explicitly distinguish rational transformations from integral supply.
The [Hughes Lean branches](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean)
and [finite notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb)
do not supply the missing pointwise existence step in the sections examined.
The cited Auro Zera head still starts with `2ee8a7ea`.
