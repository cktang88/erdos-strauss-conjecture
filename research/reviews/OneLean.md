# Independent review of the unit-quotient theorem

December 12, 2026 UTC. The [Lean module](../../ESC/One.lean) at SHA-256 prefix `eb8ad9fe5eff` agrees with the finite criterion in [One.md](../One.md) at `96086e09f69b`. I rebuilt it with Lean 4.36 against a fresh build of [Inverse.lean](../../ESC/Inverse.lean), imported the result and checked the statements and axioms of all six public theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur.

## Original family and interpretation

[Elsholtz–Tao, Remark 2.5](https://arxiv.org/html/1107.1010v6#S2.SS5.1) gives the Type I sextuple $(1,ce-1,c,(ef-1)/4,e,f)$ for $ef\equiv1\pmod4$ and $p=cef-c-f$. I checked the [v6 source](https://arxiv.org/src/1107.1010v6), lines 567–571 of `egyptian-count18.tex`. Use $(c,e,f)=(u,t,r)$. For $p\equiv1\pmod4$, reduction modulo 4 gives $f\equiv-p\equiv3$ and then $e\equiv3$. Thus the sextuple is $(1,ut-1,u,g,t,r)$ with $4g=rt-1$. The paper's parameter $c$ corresponds to $u$ in Lean. The quotient denoted by $c$ in `Inverse.Data` is fixed to 1 here.

As $r,t\ge3$, $4g=rt-1$ exceeds both factors and exceeds $2r$. Hence $p=4gu-r>2g$. The positive parameters also give $p>u$. These bounds explain why the least-residue and size restrictions lose no family member. `Family.hit` requires only the family equations. `iff_family` needs $p\equiv1\pmod4$ but no primality. `UnitHit.sol` uses the direct branch of the earlier inverse construction.

[Bello-Hernández, Benito and Fernández](https://arxiv.org/html/1010.2035v2) give the same polynomial with $u=\alpha+1$, $r=4\beta+3$, $t=4\gamma+3$. Their §4 computation for the polynomial concerns primes below $10^{14}$. The larger $2\cdot10^{14}$ computation in §6.3 concerns the full equation. These are published computational reports, separate from the Lean results.

## The adjustable bounds

All comparisons with $U,R,T$ are strict. If $u\ge U$, $r\ge R$ and $t\ge T$, then
$$
urt-URT=(u-U)rt+(r-R)Ut+UR(t-T)\ge(u-U)+(r-R)
$$
since $rt,Ut\ge1$. Thus $p+U+R\ge URT$, contrary to the strict hypothesis. Taking all three limits equal to the least positive $K$ with $K^3-2K>p$ recovers the note's symmetric test. The bound counts inputs to divisor searches. It gives no time bound for factoring them.

The forward construction in `Family.rows` needs no prime hypothesis. In reverse, the first row uses $0<u<p$ and primality to infer $\gcd(u,r)=1$ from $r\mid p+u$, then cancels $u$ from $r\mid u(4g+1)$. In the second row $4g\mid p+r$ ensures $g>0$, and division gives $u$. In the third row $4vg=tp+1$ and $v+1=tu$ imply
$$
t(4gu-p)=4g+1>0.
$$
This proves positivity of $r=4gu-p$ before using it as a natural number and recovers the required factorization. Zero divisors cannot enter any row because the corresponding dividends are positive. The reverse theorem `Rows.hit` requires primality and the residue class but no bound on the limits.

## Boundary tests

I separately proved both of the following statements in Lean against the compiled module.

* `UnitHit 5 ∧ ¬ Rows 5 1 3 3`. The family $(1,3,3)$ gives equality $5+1+3=1\cdot3\cdot3$. Replacing the strict cutoff inequality by a weak one would invalidate `iff_rows`.
* `Rows 9 4 3 3 ∧ ¬ UnitHit 9`. Here $9+4+3<4\cdot3\cdot3$ and $9\equiv1\pmod4$. The first row works with $u=r=3$, but cancellation fails. In a purported family the bounds $r,t\ge3$ force $u=1$, then $r=3$, which is incompatible with $9+1+3=3t$. This shows why primality cannot simply be omitted from this formulation.

The finite theorem characterizes a specific sufficient family. It does not assert that every prime admits a unit-quotient hit. The separate Dickson argument in the note is conditional and outside this Lean module. Its choice of $R>UB$ keeps the additional numerators $qp+1$ nonzero modulo $R$ for $q\le B$, and the common progression permits making all forms 1 modulo each other prime individually. I also compared the [earlier conditional construction](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L153-L161) for bounded initial shifts.
