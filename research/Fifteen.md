# The fourth denominator and the two branches

[Lean proofs](../ESC/Fifteen.lean) · [Offsets 3, 7 and 11](Mordell.md) · [Type II searches](Remaining.md)

For every positive integer $n$ in one of the six Mordell classes modulo 840, put
$x=(n+15)/4$, $m=x/2$, $b=nm$ and $H=\{1,2,4,8\}$ modulo 15.
Then **offset 15 fails exactly when every divisor of $b$ lies in $H$**.
Together with the first three tests this gives `fourthResidual_iff_no_small_offset` for all positive integers, covering every positive offset through 16.

Only a single factor 2 is guaranteed in $x$. For example $n=94441$ gives $x=23614=2\cdot11807$. This prime [fails through offset 19](../ESC/ElevenExamples.lean).

## Proof

The six classes imply $n\equiv1\pmod8$ and $n\equiv1$ or $4\pmod{15}$. Thus $m\equiv2$ or $8$ and $b\equiv2\pmod{15}$. All divisors of $b$ are units modulo 15. If $d\mid b$ lies outside $H$, it lies in $-H=\{7,11,13,14\}$. Each case supplies a pair of divisors of $nx=2b$ whose sum is divisible by 15.

| $d\bmod15$ | Pair |
|---:|---|
| 7 | $(1,2d)$ |
| 11 | $(1,2b/d)$ since $b/d\equiv7$ |
| 13 | $(2,d)$ |
| 14 | $(1,d)$ |

Conversely, $H$ is closed under multiplication and contains 2. If every divisor of $b$ belongs to $H$, the same holds for $(nx)^2$. A solution would give a divisor of $(nx)^2$ congruent to $-nx\equiv11$ by the [factor-pair criterion](Completion.md). This is impossible.

For prime $p=n$, the factor $p$ already belongs to $H$. Multiplicative closure reduces failure to a test on the prime factors of $m$ alone. This is `no_fifteen_iff_primes`.

## Both types always occur together at this offset

If the test succeeds, take a prime $q\mid m$ outside $H$ and put $k=m/q$. Since $m$ is in class 2 or 8, the ordered pair $(q,k)$ modulo 15 is one of
$(7,11),(7,14),(11,13),(13,14)$ or its reversal. In every case the six divisors

$$q,\quad 2q,\quad 4q,\quad k,\quad 2k,\quad 4k$$

of $x^2$ collectively represent **all four** classes in $-H$. This is `negative_classes_fifteen`. Class 11 gives a Type I divisor $c$ with $15\mid4c+1$. Class $-x$ (11 or 14) gives a Type II divisor $r$ with $15\mid x+r$.

In particular the Type II witness occurs in the fixed denominator row at $i=4$. Every Mordell prime has $p/4\ge48$ (integer division), since the only positive representatives below 192 are 1, 121 and 169. Thus the index lies within the cutoff $3i^2\le\lfloor p/4\rfloor$. Under the hypotheses of [the missing implication](../ESC/Squarefree.lean), `fourthResidual_of_not_quickII` now excludes offset 15. Any remaining Type I witness must have $s\ge19$. This supplies no guarantee of such a witness.

## Reproduction

Using the following check from the repository root, the 2,681 primes below $10^7$ left by the first three offsets split into **949 successes in both branches** and **1,732 failures in both**. The counts are a computation separate from the universal Lean proofs.

```sh
PYTHONPATH=scripts python - <<'PY'
from collections import Counter
from sympy import factorint
from probe import primes_below, early, divisors_of_square
counts = Counter()
for p in primes_below(10**7):
    if early(p):
        continue
    x = (p + 15) // 4
    divs = divisors_of_square(x)
    first = any((4*d+1) % 15 == 0 for d in divs)
    second = any((x+d) % 15 == 0 for d in divs)
    outside = any(q % 15 not in (1, 2, 4, 8) for q in factorint(x//2))
    assert first == second == outside
    counts[first] += 1
print(counts)
PY
```

## Sources checked December 12, 2026 UTC

[Andy Casafranca, §4](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L105-L112) already states the equivalence of both types and a negative Jacobi factor at 15 for the six prime classes. The units with Jacobi symbol $+1$ are precisely $H$. The Lean proofs here use explicit residue tables, include a criterion for composite Mordell inputs and connect the prime case to the cutoff in `QuickII`. No priority claim is made.

[Di Vito, §§3–4](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/89321c2fdb7366d00aedf859f7a10a04ab2b51c4/PAPER.md) studies the first denominator for general numerators. Its table row $k=15$ concerns the numerator. [Adeel-19U](https://github.com/Adeel-19U/erdos-straus-lean/tree/6c7e053153ba8e71600b82f01b77ad9830844cfa) gives Lean modular sieves beginning at 840. The [Tne-max notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) includes 15 among empirical candidate shifts. No external computation enters these proofs.
