# Independent review of the rotation bound and final implication

**December 12, 2026 UTC.** I found no gap in [Rotation.lean](../../ESC/Rotation.lean) or [Focus.lean](../../ESC/Focus.lean), SHA-256 prefixes `820568156e3d` and `0a05011a50a0`. The equivalence holds. Proving `Focus` remains open. I wrote the separate [linear exchange module](../../ESC/Linear.lean) used here, so this review concerns the two files above.

## Why the exponent loses one step

Write $A=D_t(x)$ and $U=D_t(nx)$ for divisor residues, with $r=n\bmod t$. Both $A$ and $rA$ lie in $U$. If the offset fails, $U$ avoids opposite pairs by the reduced divisor criterion. Compare [Di Vito's formalization of Rav's necessity direction](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/89321c2fdb7366d00aedf859f7a10a04ab2b51c4/egyptlean/Egyptlean/Basic.lean#L173).

If $r^{k+1}=-1$, an element $r^ka\in A$ with $a\in A$ puts $-a$ in $rA\subseteq U$, impossible. Thus $r^kA$ is disjoint from $A$ already. The case $k=0$ really does preclude failure, since $1\in A$. Each step satisfies

$$
r^{j+1}A\setminus A\subseteq(U\setminus A)\cup r(r^jA\setminus A).
$$

This gives $|r^kA\setminus A|\le k|U\setminus A|$. Coprimality makes $r$ a unit, so the left side equals $|A|$. Rearranging gives $(k+1)|A|\le k|U|$. The proof does not require $U=A\cup rA$ for composite $n$. The separate half-unit bound then gives `rotation_bound`.

* At $(p,t)=(1201,11)$, $x=303=3\cdot101$, $r=2$, $A=\{1,2,3,6\}$ and $U=A\cup\{4\}$. The offset fails. The first exponent giving $-1$ is 5. Both inequalities are sharp, $5\cdot4=4\cdot5$ and $2\cdot5\cdot4=4\cdot10$.
* At $(406561,31)$, $x=101648=2^4\cdot6353$, $r=27$, and $A=U=\{1,2,4,8,15,16,23,27,29,30\}$. The first exponent is again 5. The half-unit inequality and `rotation_bound` alone permit these sizes. Growth would give $50\le40$, detecting success. This is a local comparison. Offset 19 already succeeds for this prime.

## Logic of the reduction

At a prime satisfying `ThirdResidual`, the six classes imply $p=4M+1$ and $3\mid M$. Thus the alternate three-row test applies under its stated strict cutoff and $n>0$. The main equivalence does not use that optional test. Failure of `QuickII` rules out 15 via the fixed row. For a linear factorization $sv=ap+u$, $s+p=4uad$, direct substitution gives denominators $dau,duv,pdav$ at offset $s$. Since $s\equiv3\pmod4$, the lower bound 15 becomes 19.

In the reverse implication a hypothetical nonsolvable prime supplies `Sparse` by failure at every reduced offset, and fails `QuickII` by the existing Type II reconstruction. These are simultaneous necessary conditions. The proof uses neither sparsity as a sufficient condition for failure nor the existence of such a prime. The forward direction obtains the isolated pair from the earlier local equivalence.

I rebuilt both modules and imported them into a fresh Lean 4.36.0 test. The six public theorems have only `propext`, `Classical.choice`, and `Quot.sound` as axioms. I also verified the following consequences separately.

* For a prime satisfying `FourthResidual` and failing `QuickII`, $\mathrm{Sol}(p)\iff\mathrm{Isolated}(p)$, with no sparsity assumption.
* Negating the conjecture is equivalent to existence of a prime with `FourthResidual`, failed `QuickII`, `Sparse` and failed `Isolated`.

## A solvable prime that passes every sparsity bound

At $p=944329$ from the [support test](../Saturation.md), I checked `Sparse` by independent enumeration. For a failed offset the proved bounds apply. For each successful offset it suffices to check the smallest positive $m$ with $p^m=-1$ modulo $t$, since growth is $m(|U|-|A|)\ge |U|$. Such an exponent exists exactly when the order $h$ is even and $p^{h/2}=-1$. Then $m=h/2$, including for composite moduli.

```python
from sympy import divisors, isprime, n_order, totient

p = 944329
assert isprime(p)
hits = exponents = 0
for t in range(3, p, 4):
    x = (p+t)//4
    A = {d % t for d in divisors(x)}
    U = A | {p*a % t for a in A}
    if not any(-a % t in U for a in U):
        continue
    hits += 1
    assert 2*len(U) <= totient(t)
    h = n_order(p, t)
    if h % 2 == 0 and pow(p, h//2, t) == t-1:
        m = h//2
        assert m*len(A) <= (m-1)*len(U)
        exponents += 1
assert (hits, exponents) == (64, 21)
```

At $t=47$, the fixed Type II row succeeds with $i=12,r=1444$, which I separately checked in Lean. The same offset even has an isolated Type I pair $(u,a,s,v)=(361,3,47,60284)$ by direct divisor enumeration. Thus this example separates sparsity and local isolation from failure of the full Type II search. It supplies no instance of the antecedent of `Focus`.
