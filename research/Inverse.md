# An exact inverse test

[Lean criterion](../ESC/Inverse.lean) · [Testing lifts](ComplementLift.md) · [Review](reviews/Inverse.md) · [Probe](../scripts/inverse_probe.py)

For a prime $p\equiv1\bmod4$, every integer $0<2g<p$ gives one row. Take positive least residues

$$
r=-p\bmod 4g,\qquad t=r^{-1}\bmod4g,\qquad c=\frac{rt-1}{4g}.
$$

Both residues are 3 modulo 4, so $0<c<\min(r,t)$. The rows exist and are unique independently of the conjecture. Look for either of the following events in at least one row.

* **Direct**. The quotient $c$ divides $g$.
* **Lifted**. For $z=r$ or $t$, a divisor $a=c+kz$ of $g$ has $k\ge1$ and $11a\le g$. This requires $22c<g$. Equivalently, some $d\mid g$ satisfies $11\le d\le g/(c+z)$ and $z\mid d+4g^2$.

**Scope.** [`Inverse.conjecture_iff_mordell`](../ESC/InverseMordell.lean) proves that the conjecture is equivalent to the following statement. At every prime in the six classes $1,121,169,289,361,529$ modulo 840, either the [Type II test](Remaining.md) succeeds or at least one row has one of the two events. No preliminary offset exclusions are needed. The [review](reviews/InverseMordell.md) checks this generalization. The [complementary form](../ESC/ComplementLift.lean) tests the second event without factoring $g$. The necessary direction uses a choice of witness. It need not preserve an arbitrary solution or its particular parameters.

## Why the two events suffice

If a solution exists and Type II fails, [`quick_or_tight`](../ESC/Remaining.lean) gives positive $a,d,s,e$ with $d$ a quadratic nonresidue, $g=ad$, $2g<p$, $se=4ga+1$ and $4g\mid s+p$. These primes have $d\ge11$. Since $a\mid g$, the two factors cannot both reach $4g$. Reducing them modulo $4g$ gives exactly $r,t$. Increasing one by $4gk$ adds $k$ times the other to $c$. This accounts for both progressions. A positive lift has $a>2c$.

Conversely, take $a=c$ for a direct hit. Choose $(s,e)=(r,t+4gk)$ when $a=c+kr$ and $(s,e)=(r+4gk,t)$ when $a=c+kt$. Set

$$
d=g/a,\quad u=(s+p)/(4g),\quad v=ue-a=(ap+u)/s.
$$

The triple $(duv,pdav,dau)$ solves the equation. This construction needs only positivity and the two integral identities. For example, at $p=9666001$, $g=169$ gives $(r,t,c)=(123,11,2)$. Although $2\nmid169$, $a=13=2+11$ works. [Normalizing the coordinates](Normalized.md) sometimes eliminates the lift by changing $g$. In other examples a direct replacement must change both ordered coordinates.

## Which searches are redundant?

* A positive step $a=c+kt$ with $4g>p$ always has a [lower direct hit](Index.md) with the same inverse. This permits skipping that direction there when deciding existence.
* A direct hit with $c=1$ is precisely [a classical Type I family](One.md). The three divisor searches are complete for this subfamily alone.
* [Changing the modulus](JacobiRows.md) keeps the same pair of residues only up to $G=\gcd((rt-1)/4,(p+r)/4)$. On an infinite progression that move fails to give a hit even when the nonresidue sign transfers.

The [prime decision script](../scripts/decide_prime.py) tries the two Type II tests and then streams the entire inverse search if needed. It uses [batch inversion](reviews/ComplementLift.md) and enumerates divisors of squares with a mixed-radix counter. [The independent review](reviews/Decide.md) gives a paper bound of $O(p)$ word operations and $O(\log p)$ words of working storage with unit-cost arithmetic on $O(\log p)$-bit integers. That is exponential in the bit length. Lean verifies the mathematical criteria. The implementation and cost analysis are outside Lean. A reported miss would require independent verification.

```sh
python3 scripts/decide_prime.py --check 2 3 5 1201 729242089
python3 scripts/decide_prime.py --inverse-first 9666001 37322401 729242089
```

## What still needs proving

At the [four numerical misses](Blind.md) of the earlier restriction, Lean verifies direct hits at $g=58,338,406,1226$ respectively. The following test checks both progressions against explicit divisor enumeration in 83,720 cases, then tests 11,250 primes below $10^8$ surviving **four** offsets. These primes were not selected for Type II failure.

```sh
python3 scripts/inverse_probe.py --check --table --bound 100000000
```

In this sample the first hit needed a lift at 18 inputs, and all inputs also had some direct hit by $g=10000$. The largest first $g$ was 6801 at $15315721$. These checks say nothing about all primes. Indeed when $p\equiv1\bmod4g$, $r=t=4g-1$ and $c=4g-2>g$. Prescribing finitely many such congruences at once gives a progression of primes defeating any fixed cap. That obstruction does not ensure Type II failure. The missing theorem is a **positive** number of hits at every remaining prime.
