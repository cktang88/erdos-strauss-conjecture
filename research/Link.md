# Two missed windows can supply a new offset

[Lean proofs](../ESC/Link.lean) · [Checks](../scripts/link.py) · [Unit family](One.md) · [Opposite divisors](Collision.md)

Fix a prime \(p\equiv1\pmod4\). For \(t\equiv3\pmod4\) positive, write
\(K_t=(pt+1)/4\). Every divisor \(d\mid K_t\) supplies a target offset
and a label as follows. This requires **no initial solution**.
\[
 s=-p\bmod 4d,\qquad a=-K_t/d\bmod t.
\]
These are least nonnegative residues. In fact \(0<s<4d\),
\(0<a<t\), \(s\equiv3\pmod4\) and
\[
 st=4da+1,\qquad d\mid X_s=(p+s)/4.
\]
Indeed \(st\equiv-pt\equiv1\pmod{4d}\), so
\(a=(st-1)/(4d)\) is a positive integer less than \(t\).
The identity \(tX_s=K_t+da\) recovers its residue.
These are the links in `ESC.Link.short_edge` and `Edge.shared`.

## A restriction across indices

If two indices \(t,T\) supply \((d,a),(D,A)\) at the same \(s\),
then for \(k=1,p\) one has
\[
 s\mid a+kA\quad\Longleftrightarrow\quad s\mid kd+D.
\]
Indeed \(4dD(a+kA)+kd+D=s(Dt+kdT)\), and \(4dD\) is a unit modulo
\(s\). Thus both \(kd,D\) divide \(pX_s\) and are opposite in the
successful case. Theorem `join` gives a completion at \(s\).
For \(k=1\) the construction gives two multiples of \(p\). If
\(s<p\), write \(r=dX_s/D\) and \(h=(X_s+r)/s\). Then
\(r\mid X_s^2\), \(r\mid h^2\) by coprimality, and
\((4h-1)s=p+4r\), an explicit dual hit.

Consequently joint failure excludes all three residues
\(-a,-pa,-a/p\) for \(A\) modulo \(s\), when \(s<p\).
They are distinct if \(s\nmid p^2-1\). The union across indices can
be strictly stronger than checking each group of labels separately.

* At \(p=944329\), \((t,d,a)=(603,109,65)\) and
  \((T,D,A)=(55,19,34)\) give \(s=47\) and \(47\mid65+34p\).
* At \(p=171292489\), the triples \((3,13,2),(215,57,33)\) give
  \(s=35\) with \(2+33=35\). Here \(h=1502566\) and \(r=9766679\).

Lean checks both completions. For each of the four starting indices
the E-window, completion at that very offset, and dual test at that
modulus all miss. The labels at the indicated target from either
single starting index also miss when paired internally. These extra
checks are in `python3 scripts/link.py` using SymPy. At the earlier
controls \(p=944329,t=155,179\), the 16 and 32 divisors supply 12 and
30 distinct offsets, respectively. These controls have successful
E-windows, even though no label is 1.

## How many different targets are forced?

Assume the unit family fails. For two divisors \(d,D\) at the **same**
\(t,s\), write \(G=\operatorname{lcm}(d,D)\).
Then \(4G\mid p+s\) and \(st=4Gb+1\) with \(b\ge2\), since \(b=1\)
would give the second unit row. Thus \(2G<dt\) and \(2G<Dt\)
by `separated`. Also \(b\) divides both labels. Therefore the divisors
whose labels are prime all supply distinct offsets, even if the very
same prime repeats as a label. Indeed two prime labels at a common
offset would both equal \(b\), forcing the divisors to be equal
(`prime_labels`).

Here is a more general count on paper. Assume the E-window at \(t\)
fails and let \(m\) be the least positive integer not dividing \(K_t\).
For every nonempty set of \(n\) divisors, the number of distinct target
offsets is at least
\[
 \left\lceil n/\lfloor(t-1)/m\rfloor\right\rceil.
\]
Group the divisors by target offset and use the lcm \(G\) of each
group. Again \(st=4Gb+1\). If \(b\mid K_t\), then \(b,K_t/G\)
are opposite divisors since \(tX_s/G=K_t/G+b\). Hence \(b\ge m\).
The labels in that group are distinct multiples of \(b\) below \(t\).
This gives the bound and shows its denominator is positive. Restricting
to \(4d<p\) keeps every target below \(p\).

In particular `three` shows that under unit failure every divisor of
\(K_3\) gives the distinct offset \((8d+1)/3\), with label 2.
**This supply alone is insufficient.** At \(p=2521\),
\(K_3=1891=31\cdot61\) has no opposite pair. Its four offsets
\(3,83,163,5043\) all fail even the full completion test. In the last
case \(s>p\), but \(\gcd(s,pX_s)=1\) still holds. No choice of a second
index can help at these targets. The result gives a restriction on
simultaneous failure, with no proof that the accumulated targets force
a hit for every prime.

## Comparison

I refreshed arXiv, DataCite and GitHub searches on December 12, 2026 UTC.
OpenAlex rate limited this query. [Pasky's joint factorization memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md)
explains why composition identities valid at odd squares alone cannot
force success. [Newton](https://doi.org/10.5281/zenodo.23760689) and
[the cross-shift archive](https://github.com/linsen69/erdos-straus-cross-shift/tree/988ce4e1df43a880c86da108c748172ec165fb52)
discuss divisor constraints across shifts. I also checked
[Hughes's Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984),
[Wang's research archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm)
and [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420).
The formulas here use only elementary divisibility and the local
[completion criterion](Completion.md). All eight public theorems in
Link used only standard axioms under Lean 4.36.
