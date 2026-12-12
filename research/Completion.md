# Exact completion and a search without factoring

Reviewed December 11, 2026. The statements below are in [ESC/Completion.lean](../ESC/Completion.lean), namespace `ESC`.

**Main result.** For every prime $p=4k+1>2$, `primeSearch_iff` proves that `primeSearch p = true` is equivalent to the existence of a decomposition of $4/p$. A false result at such a prime would therefore disprove the conjecture. The missing step is to show the search always succeeds, or produce such a prime.

## From a fraction to two residue classes

For positive $n,x$, put $a=4x-n$ and $b=nx$. The denominator $x$ can occur precisely when $a>0$ and there are positive factors

$$
de=b^2,\qquad a\mid d+b,\qquad a\mid e+b.
$$

Indeed, $ayz=b(y+z)$ gives $(ay-b)(az-b)=b^2$ and both factors are positive. In the reverse direction take $y=(d+b)/a$ and $z=(e+b)/a$. Theorem `completes_iff_pair` proves both directions. Taking a least denominator and then the smaller factor gives the finite search in `sol_iff_factor`, with $n<4x\le3n$ and $d\le nx$.

If $a,b$ are coprime, $a\mid d+b$ forces $a\mid e+b$ by cancelling $b$ in $b(e+b)=(d+b)e$. Coprimality matters. For $n=6,x=2$ the factors $d=16,e=9$ have product $144$ and only the first passes modulo $2$.

For an odd prime $p$ and $p/4<x<p$, coprimality holds. Up to exchanging the factors, their shapes are $(pc,pt)$ and $(p^2c,t)$ with $ct=x^2$. In the first case $a\mid c+x$. In the second case $a\mid pc+x$, equivalently $a\mid4c+1$ since $p\equiv4x\pmod a$ and $x$ is a unit modulo $a$. Thus `completes_iff_branch` gives

$$
\exists c\mid x^2,\qquad a\mid c+x\quad\text{or}\quad a\mid 4c+1.
$$

These are the Type II and Type I tests in [Liu Lijia, December 6, Proposition 1](https://doi.org/10.5281/zenodo.24885066). In the paper $p$ must be odd when the argument uses $(a,b)=1$. Lean makes that hypothesis explicit.

## Why the search stops below p/2

The least-denominator bound $x\le(p+1)/2$ appears in [López, p. 3, citing Monks and Velingker](https://arxiv.org/pdf/2206.10319v4#page=3). Here `least_lt_half` uses the two factors to exclude the endpoint for $p\equiv1\pmod4$.

Suppose $2x\ge p$ and $y,z\ge x$. Then $a>2x$ and each residual factor is at least $(a-p)x\ge2x$. In Type II, $a\mid c+x,t+x$ forces $c,t>x$, contradicting $ct=x^2$. In Type I, $t\ge2x$ gives $2c\le x$. Thus $2x<a\le4c+1\le2x+1$. Equality forces $2c=x$ and $p=2x-1=4c-1$, a contradiction. The exact shorter search follows in `sol_iff_branch_short`.

## Three progressions suffice

Use the smaller member $u\le x$ of $ct=x^2$. The Type II test is unchanged when $c,t$ are swapped. For Type I, interchanging the factors replaces $a\mid 4c+1$ by $a\mid t+px$. Since $a\equiv3\pmod4$, $(a+1)/4$ is an inverse of $4$ modulo $a$. Theorem `testFirst_iff` therefore tests just three progressions of positive candidates $u$ with $u\mid x^2$ and $u\le x$.

| Residue condition | Origin | Example where only this test succeeds at the given x |
|---|---|---|
| $a\mid u+x$ | Type II | $p=1009, x=276, u=9$ |
| $a\mid u+(a+1)/4$ | Type I, direct | $p=1129, x=292, u=146$ |
| $a\mid u+px$ | Type I, complementary | $p=1009, x=304, u=38$ |

The kernel checks the three Boolean rows in `all_scans_needed`. These show the importance of keeping each test **at a fixed x**. They leave open the possibility that a restricted family always works at some other $x$. The theorem `completion_example_1201` also verifies Liu's failed $x=303$ at $p=1201$ along with solvability of that prime.

For each offset $r$ start at $a-(r\bmod a)$ and advance by $a$. For $x=k+t$ with $1\le t\le k$, the step is $4t-1$. The arithmetic bound in `primeSearch_budget` is

$$
3\sum_{t=1}^k\left(1+\left\lfloor\frac{k+t}{4t-1}\right\rfloor\right)
\le 3k\left(\lfloor\log_2 k\rfloor+2\right).
$$

The left side adds the full lengths of the three loops at every denominator before early exits. The proof bounds each quotient by $\lfloor k/t\rfloor$, then pairs consecutive terms at $2j$ and $2j+1$ to halve the numerator. This counts candidate slots per input. It does not estimate bit operations or Lean kernel time. For batch algorithms see [Liu, December 6, §5](https://doi.org/10.5281/zenodo.24885096).

## Source comparison and verification

- [tlliuca's Lean source](https://github.com/tlliuca/erdos-straus-lean/blob/fd879f7df5bf8ec0d89573d2faba2386a1e1dac8/ErdosStraus.lean) already gives the general bounded factor-certificate equivalence. [carlok](https://github.com/carlok/erdos-straus-offset-lean/blob/aa79d27ff20f61573cb4b0c0f142c42566769e3f/lean/ESTheorem.lean) develops offset certificates, including modular cancellation. Our implementation starts with the shared natural-number equation, proves the prime compression, then verifies the three progression scans and the bound above.
- [Adeel-19U, December 11 revision](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d74577bf5fb81ad1e1a9e733e5376aff732df72) uses congruence sieves to narrow the input classes. Those reductions can be applied before this search. [RileyBetts](https://github.com/RileyBetts/erdos-straus/tree/2e26e28b726d22b78bffbade7a1330e02ae80b42) also catalogs conic factor-pair equivalences.
- [pasky's AI campaign](https://github.com/pasky/erdos-straus/tree/47629cb612e0859e19aa919e531e8149d5bf2e87) describes the difficulty of forcing a divisor at a single input. [Potter and Foxworth](https://github.com/pottertech/erdos-straus-divisor-residue/tree/49192c51c072ccb1b2765373a56bd2ccf4b9377c) study bounded parameters. A proof using a depth restriction needs to establish that some hit occurs inside that depth.
- This was a targeted source review. No external proof library was taken on trust. `lake build ESC.Completion` and a fresh import with `#print axioms` checked the local theorems using at most `propext`, `Classical.choice` and `Quot.sound`. The examples use `decide +kernel` and the primality check uses `norm_num`. The module exposes the loop body so kernel reduction also works in importing files.
