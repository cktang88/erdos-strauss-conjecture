# What the two negative primes must accomplish

[Lean reduction](../ESC/Encounter.lean) · [Independent review](reviews/Encounter.md) · [Prime bound](../ESC/PrimeBound.lean) · [Bound review](reviews/PrimeBound.md) · [Experiment](../scripts/encounter.py)

## Exact breakdown

Start with the five hypotheses in [Core](Leaves.md) and suppose the shorter fixed branch fails. These assumptions exclude many solvable primes. No prime satisfying all of them is known here. The following statements are checked in Lean without any analytic hypothesis.

* At a given reciprocal offset $t$, put $K=(pt+1)/4$. Any two opposite divisors of $K$ can be normalized at the same $t$ to the [primitive factorization](Unitary.md)
  $$K=dav,\quad 1<a<v,\quad\gcd(a,v)=1,\quad t\mid a+v,\quad t^2\le4da^2,\quad J(d,p)=-1.$$
* The only possible $t<19$ is 11, and only in the class $p\equiv1\pmod5$. In this case a hit at 11 is equivalent to the [two factor tests](SmallRoot.md). Remove these successes.
* For the rest it suffices, and is necessary, to find an offset $t\equiv3\pmod4$ with
  $$19\le t,\qquad 11t^2<p^2,\qquad 44z^2<p^2\quad\text{for every prime }z\mid K$$
  and a divisor
  $$D\mid K^2,\qquad t^2<4D,\qquad D<K,\qquad t\mid4D+1.$$
  This is the target in **PrimeBound.Need**. Its two cases, $p\equiv1,4\pmod5$, together are equivalent to Erdős–Straus by **PrimeBound.conjecture_iff**. The universal existence step is open.

For necessity take $D=da^2$. For sufficiency use [Mixing.target](../ESC/Mixing.lean) with the reserved factor equal to one. The congruence alone with $D\mid K^2$ supplies opposite factors. The size bounds matter for the forward reduction and for cutting down the search.

## Which prime occurrences to use

There is a second equivalent target **Encounter.Need**, preserving the same offset. Choose two negative prime occurrences $q,r$ in $K$ and write $K=qrm$. Seek
$$
m^2=DE,\qquad D\ge4,\qquad t\mid4rD+1,\qquad rt^2<p^2,
$$
$$
t^2<4rD<p^2,\qquad t^2<4rq^2E<p^2 .
$$
Here $D$ is measured after removing $r$. The sign of $d$ and the identity $4dav=pt+1$ force $J(av,p)=-1$. Take $q\mid av$, $r\mid d$ with negative signs. Write $(x,y)$ for $(a,v)$ in whichever order puts $q$ in $y$. Then $y=qz$, $d=rw$, $m=wxz$, $D=wx^2$, $E=wz^2$. Conversely $rD\mid(rm)^2$, giving the one-prime test. This direction works without the size and sign restrictions. No prime is prescribed in advance. A large supply of choices does not ensure that one passes.

The [review](reviews/Encounter.md) gives a warning about orienting the search. At $p=7561,t=239$, the unique witness to the displayed test uses $q=r=37$ and $D=27225>E=4$. Insisting on distinct primes, or sorting the remaining two factors without accounting for $q^2$, loses that witness.

## A large prime can rule out a whole row

The short root gives $dt^2<p^2$ and $t^2<4da^2$ since equality would force $t\mid1$. In particular $3t<p$ and
$$
(4da^2)(4dv^2)=(pt+1)^2<(t^2+1)p^2\le4da^2p^2.
$$
Thus $44v^2<p^2$, since $d\ge11$. For $a\ge4$, the previous bound $2ad<p$ implies $7d<p$. For $a=2,3$, use $a+v\ge t$ and $pt+1\ge4da(t-a)$ with $t\ge19$ to get $7d<p$ again. Every prime dividing $K$ divides one of $d,a,v$, proving the asserted cutoff.

For $pt_0+1=4qm_0$, at index $j$ write $t=t_0+4qj$ and $m_0+pj=rh$ with $r$ prime. The cutoff requires $44j^2<h^2$. This applies even if the final witness uses a **different** prime pair. The [escape theorem](Avoid.md) gives many candidates with $h<p$ on the initial block. A small cofactor can disqualify the very row that produced it.

## Experiment outside Lean

Run `python3 scripts/encounter.py --bound 10000000`. Start with all 1,732 primes below $10^7$ in the six classes passing the four initial offset filters. They all have Type II solutions, so this experiment concerns the restrictions in isolation. For each prime, use the least nonresidue $\ell$, the smallest positive $t_0$ with $4\ell\mid pt_0+1$, and the 127 offsets $t_0+4\ell j$ for $0\le j<127$.

| Condition | Rows | Inputs with at least one such row |
|---|---:|---:|
| $19\le t$, $11t^2<p^2$ | 218,987 | 1,732 |
| Excluded by the prime bound among those rows | 87,015 | — |
| Pass the prime bound and the short divisor test | 8,306 | 1,719 |
| Also pass the two-prime test for some ordered pair | 8,222 | 1,719 |
| Can keep $q=\ell$ in that test | 5,481 | 1,673 |
| Can keep $q=\ell$ with $r\ge127$ | 3,183 | 1,469 |

Of the 177,260 eligible rows with a negative prime at least 127 in the cofactor, 75,228 violate the prime bound. The differences between the short divisor and two-prime tests here do not contradict their equivalence under the remaining hypotheses. The sample is outside those hypotheses. Replacing existence over all offsets with this fixed block would need a separate proof. See the [unconditional fixed-length barrier](FreshBarrier.md) and the [conditional obstruction to any cutoff in the least nonresidue alone](reviews/Switch.md).
