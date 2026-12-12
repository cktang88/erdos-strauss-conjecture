# Referee check of the Auro Zera claims and ED2 arguments

**Verdict, December 11, 2026.** The [local arguments](../Claims.md) correctly separate a counterexample to the advertised algorithm from a counterexample to Erdős–Straus. The [upstream Lean file](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean) compiles. Its two theorems asserting the whole conjecture both depend on an extra axiom. Its reduction and the divisor-pair construction are usable.

## What was accessible

The requested [Reddit thread](https://www.reddit.com/r/OpenAI/comments/1t5ghjy/auro_zera_solves_78_and_280_yearold_conjectures/) returned a JavaScript challenge. Its public JSON endpoint returned HTTP 403. I could not verify the post or its replies. The following checks use [Formal Conjectures issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952) and the files the issue links. They apply to GitHub revision [2ee8a7e](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/tree/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360).

### Axiom audit

The [initial concern about compilation](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-4394830465) needs updating. I ran Lean 4.36.0 and mathlib v4.36.0 on the exact source blob `949e7b2329a1f77ec4de34edd778a76a663a3222`, appending only four queries of the form `#print axioms ErdosStraus.ES_all_iff_rigid`.

| Declaration in namespace `ErdosStraus` | Dependencies beyond `propext`, `Classical.choice`, `Quot.sound` |
|---|---|
| `es_divisor_pair` | None |
| `ES_all_iff_rigid` | None |
| `ErdosStraus_conjecture` | `ErdosStraus.good_divisor_exists` |
| `ErdosStraus_conjecture'` | `ErdosStraus.good_divisor_exists` |

The [current axiom](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L754-L764) has a narrower domain than the headline description in the [issue discussion](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5468581229). It excludes 2521 and assumes failure of three witness families in addition to the six residue classes. Whether these filters cover all remaining primes, or whether a divisor pair exists whenever they fail, is precisely where proof is still needed. The [final triage comment](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5573578077) concerns inclusion of the problem statement.

The issue also links [GoldbachZera.lean, lines 120–122](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/GoldbachZera.lean#L120-L122). The lemma flagged in [this reply](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-4395614033) still fails at $N=2$. Natural subtraction gives $2-3=0$. I checked the negation of this lemma in Lean. I did not audit the entire Goldbach file.

### A concrete failure of the published search

For $n=165199609=12853^2$, I independently enumerated all $1000^2$ cells in [simple_proof.py](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/simple_proof.py#L21-L46), using integer division with remainder and testing the product modulo its candidate divisor. No cell succeeds. The following standalone check includes the exact fallback error and a valid alternative triple.

```python
from fractions import Fraction

n = 165199609
for i in range(1000):
    x = (n + 3) // 4 + i
    r = 4*x - n
    q, m = divmod(n*x, r)
    y0 = q + int(m != 0) + 1
    d0 = r*y0 - n*x
    for j in range(1000):
        d = d0 + r*j
        assert d > 0 and ((n*x % d) * ((y0+j) % d)) % d != 0

x = (n + 1) // 2
bad = x, n*x, n*n*x
good = 41309542, 176983856344, 3655561023482217224
def error(triple):
    return Fraction(4, n) - sum(Fraction(1, k) for k in triple)
assert error(bad) == Fraction(27290910978952489, 2254223911488379288788205)
assert error(good) == 0
```

The good triple is $12853$ times $(3214,13769848,284413057144808)$. I checked its cleared equation and the failure of the fallback in Lean as well. The million individual tests above are a separate computation. The general proof `progression_misses` uses a much larger symbolic modulus. I verified that `possible` gives the algorithm every opportunity it has in the source, including the branch for multiples of four, and that the extra $+1$ after the ceiling in the second loop is preserved.

### Two different claims in the README

- [Step 3](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/README.md#L124-L128) fails even on the intended inputs. For prime $p=1201$, the initial $x=301$ yields $r=3$ and $A=px=7\cdot43\cdot1201$. All three prime factors are $1\bmod 3$, so every divisor of $A^2$ is also $1\bmod 3$. The required residue is $-A\equiv2\pmod3$. I supplied the checked example `aurora_counterexample` during review. A later $x=306$ works with $y=15980,z=172727820$.
- [Lemma 3.1](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/README.md#L132-L150) uses the term “saturated” without a precise definition. For each of the 300 choices $0<k<1201$ with $4\mid 1201+k$, I independently enumerated the divisors of $1201(1201+k)/4$. Some unit residue modulo $k$ is always absent, with the least missing unit at most 11. This agrees with `no_saturation`. A claim asking for just one particular target residue would require a separate argument.

## ED2 and local verification

[Dyachenko v1, pp. 28–29](https://arxiv.org/pdf/2511.07465v1#page=28) imposes both the product identity and the simultaneous polylogarithmic bounds. Expanding the product gives $4bc=p\delta+b+c>p$. Thus `no_smallBox` correctly contradicts those joint restrictions for any fixed exponent and sufficiently large primes. The lattice counterexample meets the two coprimality hypotheses, with period one and a single integer point outside the lattice. These arguments do not exclude solutions with a large coordinate.

I also checked the [parameter audit at 17](https://github.com/phase-shift-research/erdos-straus-alpha-audit/blob/a412a0ca0a5de96bf5b46d5237570bddac8bdefc/TECHNICAL_NOTE.md) and independently compared `ed2_iff` against the exact test $(4bc-b-c)\mid pbc$ at all primes $p\le200$ and $1\le b,c\le80$. All 294400 cases agreed, including 302 successes. The example tests the parameter normalization. It does not assert that every possible parametrization fails.

I rebuilt [Basic.lean](../../ESC/Basic.lean) and [Claims.lean](../../ESC/Claims.lean) in a fresh temporary tree and checked every public theorem in the reviewed version. The reports use only subsets of the three standard axioms listed above. Reviewed SHA-256 prefixes were `e43fb4f02f16` and `07f39b7c846d`, respectively. I found no gap in the general fixed-window obstruction or the corrected ED2 equivalence.
