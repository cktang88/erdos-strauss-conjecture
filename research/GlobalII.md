# Distinct forced prime factors in the dual forms

Take a prime \(p=4M+1\) with \(3\mid M\). Let \(4<L\le p\) be a lower bound for every prime nonresidue modulo \(p\) that does not divide \(d\), for **any** \(0<d<p\) with \((d/p)=-1\). The choices \(L=d=\ell\), the least positive nonresidue, work whenever \(\ell>4\). Such a nonresidue exists by counting the nonzero squares in the prime field. The least one is prime by multiplicativity. On the six residual classes modulo 840, quadratic reciprocity and the supplement for 2 make 2, 3, 5, 7 residues, so \(\ell\ge11\). For \(d=\ell\) one may even take \(L\) to be the **second** prime nonresidue if it is below \(p\). The Lean statement takes the lower bound and character as inputs.

For each \(0<2i<L\) put
\[
 N_i=p+4di^2,\qquad m_i=4di.
\]
In [GlobalII.lean](../ESC/GlobalII.lean), `forced_prime` gives a prime \(q_i\mid N_i\) with \((q_i/p)=-1\). Indeed \((N_i/p)=(d/p)=-1\) since \(0<i<p\), so some prime factor has negative sign. These primes are **pairwise distinct** for fixed \(d\), independently of how one selects them. By `disjoint`, a shared prime at \(i<j\) divides \(4d(i+j)(j-i)\). It exceeds 4, cannot divide \(d\) since it would then divide \(p\), and exceeds both remaining factors. Thus even before imposing any failure there are at least \(\lfloor(L-1)/2\rfloor\) distinct negative primes among these forms. No offset dividing \(M\) is assumed.

Now suppose `¬ QuickII M`, failure of the complete two-row Type II test. By `simultaneous` each one of these primes satisfies
\[
  q_i c\not\equiv-1\pmod{m_i}\qquad(c\mid N_i/q_i).
\]
In fact `rescue` applies to **every** divisor \(z\mid N_i\). If \(z=m_i b-1\), set \(h=dib,\ r=di^2,\ w=db^2\). Then \(h^2=rw\) and
\[
  z=4h-1\mid p+4r,\qquad z\mid 4pw+1
\]
by \(4w(p+4r)=4pw+1+(4h-1)(4h+1)\). The existing transfer gives `QuickII M` even when this particular \(h\) exceeds its cutoff. In ordinary arithmetic one also excludes \(-p\) modulo \(m_i\) by replacing \(z\) by \(N_i/z\), since \(N_i\equiv p\) is a unit there.

Moreover, `rescue_negative` proves that any successful \(z\) has \((z/p)=-1\). Reciprocity and the divisibility imply
\[
 (z/p)=(p/z)=(-4di^2/z)=-1,
\]
since \(z\equiv-1\pmod{4d}\) gives \((d/z)=1\) and \(z\equiv-1\pmod{4i}\) gives \((i/z)=1\). Hence one can test only multiples of negative prime factors, taking the union over all of them. At \(p=204481,d=11,i=3\), all three primes in \(N_i=19\cdot41\cdot263\) are negative but the unique successful divisor is 263. Choosing only the first prime would lose this hit.

## Test and limitation

At \(p=2521, d=L=11, i=2\), \(N_i=2697\) has negative prime factor 29. The composite divisor \(z=3\cdot29=87\) works with \(b=1\), whereas 29 alone misses. At \(p=1201,d=11,L=13\) the six forced primes are 83, 17, 1597, 127, 13, 557 in order. All six forms miss even allowing *every* divisor. This refutes the proposed shortcut to positivity restricted to the guaranteed disjoint range with \(d=\ell\). It gives no counterexample to Type II itself. The unresolved issue is forcing an appropriate residue among divisors as \(d,i\) vary. The prime factors above may be larger than \(p\).

The examples can be checked from the repository root.

```python
from scripts.probe import nonresidues
from scripts.rotation import divisors

for p in (1201, 2521, 204481):
    d = next(nonresidues(p))
    L = next(q for q in nonresidues(p) if q != d and len(list(divisors(q))) == 2)
    for i in range(1, (L+1)//2):
        ds = list(divisors(p+4*d*i*i))
        qs = [q for q in ds if len(list(divisors(q))) == 2
              and pow(q, p//2, p) == p-1]
        print(p, i, qs, [z for z in ds if (z+1) % (4*d*i) == 0])
```

## Relation to prior work

The divisor criterion and complementary forms occur in [Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271), with \((\alpha,u,a,s)=(d,i,b,z)\), stated for primes 1 modulo 24. The addition here is the simultaneous distinct negative prime supply for these forms, formalized separately from the congruence rescue. See also the [joint factorization notes](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md), [Hughes's fixed-offset Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean), a [finite search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and [Trybushnyi on the exceptional set](https://arxiv.org/abs/2611.14167v2). No pointwise positivity claim or priority claim is inferred from those sources.
