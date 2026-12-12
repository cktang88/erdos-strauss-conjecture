# Independent review of the prime-cube obstruction

**December 12, 2026 UTC.** I found no gap in [Multipliers.lean](../../ESC/Multipliers.lean) or the [accompanying argument](../Multipliers.md). Reviewed SHA-256 prefixes were `e7fd3978eaf1` and `cf80b96dbb0d`. The construction defeats descent to a proper divisor of the specified modulus. Other moduli can still succeed.

## The forced divisor

Let $q=4h-1$ and $d\mid h^2$. Given $0<r<q$ and $q\mid p+4r,p+4d$, cancellation gives $d=r+tq$ for an integer $t\ge0$. Positivity of $r$ and $d\le h^2\le q^2$ make $t<q$. We have $d\mid(r-t)^2$ since $r-t=d-4ht$. For $t>r$ the nonzero square is less than $tq$. For $0<t<r$ it is bounded by $(r-1)^2$, strictly less than $r+q$ under the stated hypothesis. Both are impossible. The only cases left are $d=r$ and $d=r(q+1)$, so $r\mid h^2$. The argument does not imply $d=r$.

I enumerated every $1\le h\le 10^4$ and every $d\mid h^2$ via SymPy. With $r=d\bmod(4h-1)$ there were 96,795 cases with $0<r$ and $r^2+1<q+3r$. All satisfied $r\mid h^2$, including 13,477 with $d\ne r$.

### Equality fails infinitely often

An independent extension of the $p=109$ check takes any $k\ge1$ and sets

$$
r=4k+2,\qquad h=k(4k+1),\qquad q=4h-1,\qquad d=(4k+1)^2.
$$

Then $r<q$, $r^2+1=q+3r$, $d=r+q$, and $d\mid h^2$. But $2h=(4k-1)(2k+1)+1$, so $2k+1>1$ cannot divide $4h^2$. In particular $r\nmid h^2$. I checked all these algebraic assertions in a separate Lean 4.36.0 test.

There are even arbitrarily large Mordell primes realizing each such equality with $210\mid k$. Indeed $q\equiv-1\pmod{840}$, and $q=r^2-3r+1$ is coprime to $r$. The congruences $p\equiv1\pmod{840}$ and $p\equiv-4r\pmod q$ therefore specify a unit class modulo $840q$. Dirichlet's theorem applies. Then $q\mid p+4d$ automatically. This last progression argument is on paper. It makes no claim that $q$ is prime.

## Checking the obstruction and the scope

The prime $\ell$ chosen after fixing $N$ is larger than $840N!$, so the Chinese remainder step for $p$ combines coprime moduli and unit residues. Choosing $p$ arbitrarily large is legitimate with $\ell$ held fixed. The only admissible proper divisor of $\ell^3$ is $\ell$ itself, since the divisors 1 and $\ell^2$ are 1 modulo 4. The forced divisor would be 7, which is outside the divisors of $((\ell+1)/4)^2$ since $\ell\equiv3\pmod7$. At the original cube the relation $7w=H^2$ supplies both branches of the dual and factor test. This uses the exact relation between the forms in [Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271). I also checked the related affine-divisor comparison with [Pasky's Theorem 2.1](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/FIXED_MODULUS_SHOTS.md).

For $N=3$ I independently obtained $\ell=5099$, $p=2167700882623921$ by CRT and a prime search. I checked $p\equiv1\pmod{5040}$, $\ell^3\mid p+28$, and the dual and factor congruences. Direct enumeration ruled out all replacement divisors at $\ell$.

For the note's smaller illustration, I checked that $1764193201$ is prime, $p+28=31^3\cdot59219$, and both search rows fail through index 4. At index 5 the divisor 25 works in both. I rebuilt the module, imported the result in a new test and verified the following three assertions together.

```lean
Transfer.DualAt 441048300 7448 7 ∧
TwoShift.FactorAt 441048300 7924672 7448 ∧
¬ ∃ d, Transfer.DualAt 441048300 8 d
```

The three public theorems used only `propext`, `Classical.choice` and `Quot.sound`. Failure at the selected proper divisors gives no obstruction to the successful index 5 and does not imply failure of the short Type II tests.
