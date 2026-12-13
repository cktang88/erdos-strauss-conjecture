# Review of the base-three lift

I checked [ThreeLift.lean](../../ESC/ThreeLift.lean) at SHA-256 prefix `7017eab92f99`. **No gap found.** Lean 4.36.0 checked the six public results using subsets of `propext`, `Classical.choice` and `Quot.sound`. A nonempty chain always implies a strict order-three coset excess at its final offset. The converse is not used.

## Last digit

Write $u+qv=sk$ and $x-y=sd$ with $3\mid s$ and $3\nmid ud$. The three choices for the numerator divided by $s$ have residues $ky,ky+ud,ky+qvd$ modulo 3. Since $qv\equiv-u\pmod3$, exactly one is zero. Natural subtraction in the theorem is safe because $3s\nmid x-y$ forces $x>y$. In the induction the two updated divisors are allowed to share factors. The product condition across successive steps guarantees divisibility individually. At the final row $pt+1=4qmn$, $3\mid t$ excludes 3 from $mn$. The statement `rigid` assumes actual insolubility and a starting pair.

Take the **last** step, relabeling its current modulus $s$, its final modulus $t=3s$ and its budget $z$. Since $3\mid s$, the kernel of reduction on units from $3s$ to $s$ is $H=\{1,1+s,1+2s\}$, cyclic of order three. Every lift of a unit is a unit since the two moduli have identical prime support. Put $K=(pt+1)/4$, and let $S$ be its divisor support modulo $t$. The previous pair $u,v$ divides the earlier budget individually. Hence $ux,uy,qvx,qvy$ divide $K$ and are units modulo $t$. In the coset $C=uyH$ the elements $ux,uy$ are distinct and belong to $S$. The elements $-qvx,-qvy$ are distinct and belong to $-S$ in the same coset. Thus
$$|C\cap S|+|C\cap(-S)|\ge4>3.$$
This includes $q=1$ and arbitrary composite markers. The argument needs the final row equality and at least one step. A zero-step chain already assumes the target pair. A single digit calculation without a row need not take place among units.

## Numerical checks

At $840841$ the offset is 27 and $K=5675677=7\cdot29\cdot73\cdot383$. Starting with $(1,29)$ the three sums modulo 9 have residues $(3,0,6)$. The selected pair $(7,29)$ gives residues $(9,0,18)$ modulo 27. The result is $(511,29)$ with sum $20\cdot27$. Cancelling no factors leaves multiplier 383. I checked the denominators $(222140,3914260,4772341924357)$ by cross multiplication. The final coset is $\{7,16,25\}$ with three residues of $S$ and two of $-S$.

I independently counted the fibers for $p=2636929$. Every positive-length chain requires $9\mid t$ and $t\equiv3\pmod4$, hence $t\equiv27\pmod{36}$. Among all 22085 such positive offsets with $11t^2<p^2$, **none** has a strict excess, even before imposing any prime-factor or unit-row tests. The only rows with any opposite pair are 3159, 9351 and 175887, each with maximum fiber sum 2. The first two have $-1$ in the support. Thus the [earlier coset obstruction](Cosets.md) applies here, including the sole surviving opposite row at 175887. This is a finite result on a solvable input, with no conclusion about larger offsets or other mechanisms.

```python
from collections import Counter
from math import isqrt
from sympy import divisors

p = 2636929
hits = []
for t in range(27, 1 + isqrt((p*p-1)//11), 36):
    S = {d % t for d in divisors((p*t+1)//4)}
    s = t//3
    counts = Counter(d % s for d in S)
    excess = max(counts[c] + counts[-c % s] for c in counts)
    assert excess <= 3
    if any(t-d in S for d in S):
        hits.append((t, excess, t-1 in S))
assert hits == [(3159, 2, True), (9351, 2, True), (175887, 2, False)]
```

## Family 382 comparison

I checked [OpenAI's scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md), [complex Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/Schanuel.lean#L40-L41), [the exponential disk](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicSchanuel.lean#L29-L36), and [the logarithm measure](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L30-L40). The last concerns nonzero polynomial evaluations for a fixed finite tuple of algebraic inputs with rationally independent logarithms. Constants can depend on the tuple. A lower bound on a nonzero evaluation does not force divisors of a varying cofactor to agree to one specified precision and separate at the next. The related [fixed S-part estimates](https://arxiv.org/abs/1708.08290) likewise have a different target. This was source inspection only. No external theorem enters the local proof.
