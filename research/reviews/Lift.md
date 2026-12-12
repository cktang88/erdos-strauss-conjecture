# Independent review of changing one unit fraction

**Verdict, December 12, 2026 UTC.** The [proof](../../ESC/Lift.lean) and [exposition](../Lift.md) checked at SHA-256 prefixes `95444b358da7` and `50f998a32db8` agree. I found no gap. The obstruction at $1201$ applies to smaller **prime** inputs. Explicit composite sources work there.

## Elimination and bounds

With $q<p$ and $g=p-q$, subtracting the unit-fraction equations gives
$$
(pq-4gx)X=pqx.
$$
Thus $0<d=pq-4gx<pq$ and $d(pq+4gX)=(pq)^2$. For distinct primes the only possibilities below $pq$ are $1,p,q,q^2$. The last gives $4x=q$. For odd prime $q$ both primes are coprime to $4g$, so each remaining nonunit case forces a corresponding prime factor of $x$.

* For $d=p$, write $x=ph$. Then $q=4gh+1$ and $s=4qh-1=4ph-q$. The residual fraction is $s/(pqh)$. We have $q^2=p+gs$ and $J(q,s)=1$, hence $J(p,s)=1$.
* For $d=q$, write $x=qh$. Then $p=4gh+1$, $s=4h-1$, and $q=1+gs$. The residual fraction is $s/(qh)$ with $J(q,s)=1$.

In both lines the residual denominator has form $ab$, with $a$ prime, $J(a,s)=1$, and $4b=s+1$. If $v\mid b$ then $4v\mid s+1$, so $J(v,s)=1$ by [the periodicity lemma](../../ESC/SieveDepth.lean). Every divisor of $(ab)^2$ therefore has character 1. A two-term completion supplies a divisor congruent to $-ab$ modulo $s$, impossible since $s\equiv3\pmod4$. This argument works at composite $s$.

The surviving $d=1$ gives $X=pqx$ and $p^2-1=g(4x+p)$, with odd quotient. Thus $2g\nmid p^2-1$, which excludes all gaps up to $B$ whenever $p\equiv1\pmod{840B!}$. Also $q^2-1=g(4x-q)$, and $q\equiv p\equiv1\pmod4$ forces the positive offset $4x-q$ to be at least three. The equality example $(q,p)=(1481,732601)$ has $4\cdot371-1481=3$. I checked both cleared equations and the primality assertions independently.

## Two boundary tests

The necessary congruence holds at $(q,p)=(29,53)$ with $x=16$, but that denominator fails at $29$. At offset 35 the divisors of $29\cdot16$ have residues $1,2,4,8,9,11,16,22,23,29$, disjoint from their negatives. I checked this consequence after a fresh import.

```lean
import ESC.Lift
open ESC ESC.Lift

example : (53:ℕ)*29 = 4*(53-29)*16+1 ∧ ¬ Shared 29 53 := by
  refine ⟨by decide,?_⟩
  rintro ⟨x,X,y,z,hx,hX,hy,hz,eq,ep⟩
  have hd := (rigid (by norm_num) (by norm_num) (by decide) (by decide) hx hX hy hz eq ep).1
  have : x = 16 := by omega
  subst x
  have h : ¬ Completes 29 16 := by
    rw [← testFirst_iff (by norm_num) (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  exact h ⟨y,z,hy,hz,eq⟩
```

At $p=1201$ the congruence leaves only $721$ and $1105$ among $1\le q<p$. The separate $q=2$ check is necessary for the proof since the coprimality calculation uses oddness. Composite sources can evade rigidity. I checked in Lean that $q=265$ with $x=85$, and $q=901$ with $x=901$, both work at the same target triple $(1082101,306,16218)$. The second example belongs to a simple family. If $3/(3M+1)=1/y+1/z$, then taking $q=3M+1$, $p=4M+1$, $x=q$, $X=pq$ works because $4q=3p+1$. This auxiliary statement also checked in Lean.

## Independent checks

I rebuilt `Lift.lean` with Lean 4.36 and checked the six public theorems by import. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`.

For every pair of odd primes $q<p<1000$, I enumerated all $d\mid(pq)^2$ below $pq$, retaining integral positive $x=(pq-d)/(4g)$ and $X=pqx/d$ with $4x>q$. I reduced $(4x-q)/(qx)$ to $s/b$ and enumerated factors $uv=b^2$ with $s\mid u+b$ and $s\mid v+b$, then checked the reconstructed equations directly. Of 13,861 pairs, 143 satisfied the congruence for $d=1$ and 23 had a lift. All observed lifts had $d=1$. This computation is separate from the universal proof.

[Elsholtz and Tao, Proposition 1.6 and §4](https://arxiv.org/pdf/1107.1010v6) concern character obstructions at odd squares. The [p4rakernel lemma at 33fb141](https://github.com/umpolungfish/p4rakernel/commit/33fb1416194e93fe67b464fdcd59e1f9cfb7eca6) scales a solution from a divisor, the [polynomial descent note at e3e21b0](https://github.com/ConfusedDuckCollectibles/Research1/blob/e3e21b05a15d9c00e07af08e6cf9694978986016/discoveries/erdos-straus-polynomial-descent/README.md) concerns polynomial identities, and the [search notebook at 8184c78](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) describes finite computations. These sources do not justify keeping two fractions fixed between primes.
