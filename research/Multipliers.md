# Why a common prime factor can fail

[Lean proof](../ESC/Multipliers.lean) · [Three Type II searches](TwoShift.md)

Suppose $p=4M+1$ and $Q=4H-1$ is a successful Type II modulus. There are positive $r,w$ with $rw=H^2$ and

$$ Q\mid p+4r,\qquad Q\mid4pw+1. $$

One possible descent is to take a prime factor $q\equiv3\pmod4$ of $Q$. It still divides both forms, so one might hope to obtain a witness at $q$, possibly with **different** $r,w$. This can fail at arbitrarily large common prime divisors, even after excluding an arbitrarily long initial segment of dual moduli.

## How much freedom does a substitute divisor have?

Let $q=4h-1$ and suppose $q\mid p+4r$ with $0<r<q$. Primality of $p,q$ is unnecessary. Theorem `ESC.Multipliers.forced_divisor` proves

$$ r^2+1<q+3r,\quad d\mid h^2,\quad q\mid p+4d
\quad\Longrightarrow\quad r\mid h^2. $$

Consequently under complete Type II failure every such $q$ with the strict bound fails precisely at the divisibility requirement, and no substitute $d$ can fix it.

To prove this, cancel $4$ modulo $q$ and write $d=r+tq$. If $t=0$ we are done. Otherwise $1\le t<q$ by $d\le h^2\le q^2$. Since $r-t=d-4ht$, we have $d\mid(r-t)^2$. For $t>r$ the positive square is less than $tq<d$. For $t<r$ the positive square is at most $(r-1)^2<r+q\le d$. This leaves $t=r$, which gives $r\mid d$.

The strict inequality is sharp. At $p=109$, $q=19$, $h=5$, $r=6$ we have $r^2+1=q+3r$. Here $6\nmid25$, yet the replacement $d=25$ succeeds. This is `equality_case`.

## An infinite obstruction

For each $N$, choose a prime $\ell>\max(N,840N!)$ congruent to $3\pmod{28}$. Choose arbitrarily large primes $p$ satisfying

$$ p\equiv1\pmod{840N!},\qquad p\equiv-28\pmod{\ell^3}. $$

The moduli are coprime, and the residues are units. The Chinese remainder theorem and Dirichlet's theorem give both choices. For $Q=\ell^3$ we have $28\mid Q+1$, so $7\mid H=(Q+1)/4$. Thus $r=7$, $w=H^2/7$ work at $Q$. The only proper divisor of $Q$ congruent to $3\pmod4$ is $q=\ell$. At $h=(\ell+1)/4$ the forced divisor theorem applies, but $7\nmid h$ because $\ell\equiv3\pmod7$. It follows that **no divisor of $h^2$ works**, and by [factor duality](TwoShift.md) no replacement $w$ works there either.

All dual moduli $4a-1\le N$ also fail. The congruence for each is identical to that at $p=1$. A dual hit there would give a positive fixed index at most $(1-1)/4=0$ by [transfer](Transfer.md). Lean proves the whole construction in `prime_cube_obstruction`.

This gives primes in the Mordell class $1\pmod{840}$. It does not enforce failure of the early **fixed** offsets throughout the family. For a concrete illustration, $p=1764193201$ and $\ell=31$ give $p+28=31^3\cdot59219$, $H=7448$ and $w=7924672$. Trial division verifies primality. The [probe](../scripts/probe.py) finds that offsets 3, 7 and 11 all fail and that the two original rows first succeed at index 5. The example checks the local descent failure and illustrates why it gives no counterexample to the conjecture. The proof does not rule out using a modulus unrelated by divisibility to $Q$.

## Source comparison, December 12, 2026 UTC

[Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) gives the two forms. [Pasky's fixed-modulus analysis, Theorem 2.1](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/FIXED_MODULUS_SHOTS.md) studies general affine forms $\alpha p+\beta$ and allows exceptional divisors below $4\max(\alpha,\beta)^5$. Here $\alpha=1,\beta=4r$, and the quadratic threshold in $r$ has a checked equality exception. The [joint factorization memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md) also explains why universal polynomial identities alone face an obstruction at squares. The descent above fails already at primes.

[Murakami's Lean project](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c/lean/quarter-range) studies quantitative modulus avoidance under GRH, while [the covering notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) investigates periodicity of a finite search. The present family gives no rate in $p$ and uses no GRH hypothesis. All three public theorems checked in Lean 4.36.0 with only `propext`, `Classical.choice` and `Quot.sound`.
