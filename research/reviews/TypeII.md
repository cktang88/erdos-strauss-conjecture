# Independent review of the two divisor tests and their cutoffs

**Verdict, December 11, 2026.** I found no mathematical gap in [TypeII.lean](../../ESC/TypeII.lean) or [SieveDepth.lean](../../ESC/SieveDepth.lean). The first module proves an exact disjunction of tests. The second shows that bounds on two particular parameters cannot be fixed independently of the prime. It leaves the existence of a witness at each prime open. The author clarified the comment on `sol_iff_shortSieve` during review to avoid suggesting that both branches always succeed.

## Sources and scope

- [Dahan, Theorems 3.9 and 3.14, pp. 13–15](https://arxiv.org/pdf/2608.24035v2#page=13) uses $s\mid ap+u$ with $4ua\mid s+1$ for Type II or $4ua\mid s+p$ for Type I. The Type I statement there assumes $p\equiv1\pmod{24}$ and coprime $u,a$. Lean proves the **disjunction** equivalent to `Sol p` for every odd prime, with no coprimality condition on the search pair. It does not claim to classify each ordered triple by type.
- [Trybushnyi, Lemma 2.1](https://arxiv.org/pdf/2611.14167v2#page=6) gives the Type II construction with numerator $K$. Setting $K=4$ and renaming the paper's $(a,c,d)$ to $(u,a,d)$ gives the same modulus $4uad-1$. The local argument uses no analytic estimate. For comparison [mathdiscoveries](https://github.com/mathdiscoveries/erdos-straus-type-ii) describes a conditional analytic step in its fixed-shift result.
- [Murakami's search-depth project](https://github.com/planicrand/erdos-straus-depth-lean/tree/main/lean/quarter-range) studies quantitative avoidance of Type II moduli under Dirichlet GRH. The local fixed-cutoff result uses Dirichlet's theorem on primes in progressions. Its proof makes no claim on the size of the first prime relative to the cutoff.

## Arithmetic checked

1. For $n=kw$, $an+u=sv$, $s+k=4uad$, multiplication gives $4uadv=an+u+kv$. Dividing by $nuadv$ gives denominators $duv,ndav,wdau$. The hypotheses force $k,w,s,v,d$ positive. In the converse, choose any denominator $x<p$, write the others $gr,gt$ with $(r,t)=1$, and let $c=4x-p>0$. Then $cgrt=px(r+t)$, with $(c,px)=1$ and $(rt,r+t)=1$. Hence $c\mid r+t$ and $rt\mid px$. Splitting off $p$ if present gives the required $k\in\{1,p\}$.
2. For $p\equiv1\pmod4$, reorient to $a<v$. In Type II, $a(4uvd-p)=u+v$ and the positive factor is at least 3, so swapping $u,v$ suffices. In Type I, $a=v$ would force $4a^2d-1\mid p$ with this divisor bigger than one and congruent to three modulo four. Thus $a,v$ can be ordered. Now $u<p$ and $sv=ap+u<pv$ give $s<p$. From $4ua\le s+k<2p$ follows $2ua<p$. These bounds concern the reoriented witness.
3. Set $m=uad$, $r=u^2d$. Then $r\mid m^2$ and $s\mid kp+4r$. In reverse, write $r=ug$ and $m=ag$ with $(u,a)=1$. The square divisibility implies $u\mid g$. Since $(s,k)=1$ and $s+k=4m$, cancellation of $4g$ is valid. For $k=p$, $0<s<p$ supplies this coprimality. In `DualSweep`, $s=4h-1$ and $1\le h\le\lfloor p/4\rfloor$ covers every admissible modulus below $p$.
4. If $p\equiv1\pmod s$ then a Type II witness has $4ua-1\le s\le a+u$, impossible. For Type I, $p\equiv1\pmod{4d}$ gives $s\equiv-1\pmod{4d}$. Consequently $(d/s)=1$ for the Jacobi symbol. But $4u^2d\equiv-p^2\pmod s$ and $(p,s)=1$ would give a nonnegative square equal to $-1$. No primality assumption on $s$ is required.
5. For $L=840J!$, $q=L-1$, $r=1+L(L-3)$ one has $r\equiv1\pmod L$ and $r\equiv-1\pmod q$. Dirichlet gives arbitrarily large primes in the reduced class $r\pmod{Lq}$. The single pair $(u,a)=(1,1)$ with $s=q$ passes both tests. Yet $s\le J$ is excluded for Type II and $d\le J$ for Type I by the two obstructions above. This does **not** exclude bounded $(u,a)$, or large $d$ with small $s$ in Type I.

## Independent Lean check and a warning for future work

I rebuilt Basic, TypeII, SieveDepth and Completion from copied sources in a temporary tree under Lean 4.36.0. A separate import and `#print axioms` audit of the construction, the three sieve equivalences, the square reconstruction, the two avoidance lemmas and the joint obstruction reported only subsets of `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 prefixes were `9e63098cecc7` for TypeII, `de4cfb0bb5ec` for SieveDepth and `c91d05b233d5` for [the accompanying note](../TypeII.md).

Both searches decide the same existence problem. Their individual indices do not in general match. For example $p=1009,h=10$ passes the Type II square test with $r=50$, although $x=\lfloor1009/4\rfloor+10=262$ has no completion. I compiled both checks below against the fresh modules.

```lean
module
import ESC.SieveDepth
import ESC.Completion
open ESC

example {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    DualSweep p ↔ primeSearch p = true := by
  have := hp.two_le
  exact (sol_iff_dualSweep hp hm).symm.trans (primeSearch_iff hp (by omega) hm).symm

example :
    (∃ r : ℕ, r ∣ 10^2 ∧ 4*10-1 ∣ 1009+4*r) ∧ ¬ Completes 1009 262 := by
  refine ⟨⟨50,by decide,by decide⟩,?_⟩
  rw [← testFirst_iff (by norm_num : Nat.Prime 1009) (by decide) (by decide)
    (by decide) (by decide)]
  decide +kernel
```
