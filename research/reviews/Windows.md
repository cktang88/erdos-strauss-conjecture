# Independent review of the four Type I searches

**Verdict, December 11, 2026.** I found no gap in [Windows.lean](../../ESC/Windows.lean), including `conjecture_iff_windows`. I reproduced the [probe](../../scripts/probe.py) results in [Remaining.md](../Remaining.md) and checked the exceptional example independently. The example rules out simply fixing the least nonresidue after fourteen failed indices. It has a Type II hit at index fifteen, so it does not test the implication after *all* eligible indices fail.

## Source comparison and bounds

[Elsholtz and Tao, §3, p. 18](https://arxiv.org/pdf/1107.1010v6#page=18) use the product $ef(cd)^2(ac)$ in the Type I count. Under their $(a,b,c,d,e,f)=(a,v,u,d,e,s)$ this becomes $se(ud)^2(ua)$. Their Lemma 2.8 bounds the product up to a constant. The local proof uses the short orientation $s<p$ and $s+p=4uad$ to obtain $2uad<p$. As $se=4a^2d+1\le5a^2d$,

$$8se(ud)^2(ua)\le5(2uad)^3<5p^3.$$

Thus $5p^3\le8SEB^2C$ forces at least one **strict** inequality $s<S$, $e<E$, $ud<B$ or $ua<C$. The threshold allows equality. A limit of one closes its row because all coordinates are positive. The four limits can vary with the prime and the squared coordinate is $ud$.

The refinement here is a verified constant and separate cutoffs. The product and the exponent $3/5$ already occur in the paper. [Liu, §5](https://doi.org/10.5281/zenodo.24885096) treats interval algorithms. [Daley's repository](https://github.com/brian-egra/erdos-straus-sub-4-7) discusses a sharper pointwise counting claim and auxiliary Lean files. [Adeel-19U](https://github.com/Adeel-19U/erdos-straus-lean) and [RileyBetts](https://github.com/RileyBetts/erdos-straus) document adjacent Lean work. The local theorem makes no claim of priority, faster bit complexity or a lower bound on the number of solutions.

## Soundness and coverage

| Coordinate | Why a hit suffices |
|---|---|
| $s$ | With $x=(s+p)/4$, use `sol_of_square_modulus` at $k=p,m=x$. Primality and $0<s<p$ give coprimality. |
| $e$ | Let $u=(a+v)/e$. The identity $4avd=pe+1$ implies $4uadv=ap+u+pv$, with all factors positive. |
| $b=ud$ | Write $a=(s+p)/(4b)$ and $d=b/u$. The divisor $bu$ of $(ba)^2$ has complement $a^2d$. The first-row construction applies. |
| $c=ua$ | The last two divisibility conditions are the linear sieve certificate with $k=p$. Positivity of $c$ forces $u,a>0$, so $ap+u>0$ also forces $s>0$. |

Every `TightI` certificate supplies the corresponding row when its coordinate is below the limit. Each row produces `Sol` independently. The theorem `sol_iff_windows` needs primality, $p=4M+1$ and $3\mid M$ for the local two-branch reduction. The global converse correctly separates a successful `QuickII` from a failed one and instantiates the universal cutoffs at $(p^3,1,1,1)$ in the latter case. This choice proves sufficiency without an efficiency claim.

## Independent check of 7,257,721

I ran the default Python probe and separately implemented a smallest-prime-factor sieve in C++ with different loop order for Type I. Both found 2,681 residual primes below $10^7$, all with Type II hits. Exactly 11 first hit after index 12. The only one needing a second squarefree nonresidue was $p=7257721\equiv121\pmod{840}$. The largest first index was 27 at $p=8803369$.

- Trial division confirmed primality. A direct loop over complementary divisors at indices 1 through 15 found no earlier hit and returned the fixed-denominator pair $93025,35390601$ at $x=1814445$, modulus 59. Neither first-row nor second-row success occurs through 14.
- Euler's criterion gives 37 and 41 as the first two positive nonresidues. For each $d$ I enumerated $z=au$ in $p+15\le4dz<2p$, set $s=4dz-p$, and tried every divisor $a$ of $z$, checking $s\mid4a^2d+1$. For 37 the inclusive range is $49039\le z\le98077$. All 605,184 pairs failed. For 41 there were two hits out of 541,613 pairs, $(a,s)=(835,99)$ and $(131,25355)$.
- The latter has $u=339,v=37498,e=111$. Its coordinates $(s,e,ud,ua)=(25355,111,13899,44409)$ show the value of checking the complementary factor. The least equal cutoff is 11903. This witness enters via the $e$ row alone at those limits. The other witness at $d=41$ can enter other rows.

I recompiled a copy of Windows against the project dependencies, imported the new module and audited the four public theorems with `#print axioms`. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The following additional kernel checks passed. The population counts and exhaustive negative search at $d=37$ remain computational checks outside Lean.

```lean
import ESC.Windows
open ESC

example : 8 * 11902^5 < 5 * 7257721^3 ∧ 5 * 7257721^3 ≤ 8 * 11903^5 := by
  decide +kernel
example : Windows 7257721 11903 11903 11903 11903 := by
  exact .inr (.inl ⟨111,131,37498,41,by decide,by decide,by decide +kernel,by decide +kernel⟩)
example : Transfer.FixedAt 1814430 15 93025 := by
  unfold Transfer.FixedAt
  decide +kernel
example : Eqn 7257721 521184702 1461717768473518 1820769 := by
  unfold Eqn
  decide +kernel
```

Reviewed SHA-256 prefixes were `4ec92a44b4d4` for Windows, `19b04f8088af` for the probe and `51f171ebca0d` for the note.
