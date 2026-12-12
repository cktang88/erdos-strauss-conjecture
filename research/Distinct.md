# Distinct denominators and the exact two-term criterion

Reviewed December 11, 2026. The local proofs are in [ESC/Distinct.lean](../ESC/Distinct.lean).

## What the input convention changes

[Elsholtz and Tao, equation (1.1)](https://arxiv.org/abs/1107.1010) count ordered triples and allow repetitions. [DeepMind’s formal statement of Erdős Problem 242](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean) asks for strictly increasing denominators at every input greater than two.

For existence, the full relation is

$$
\operatorname{Strict}(n) \iff \operatorname{Sol}(n) \land n>2 .
$$

This is `ESC.strict_iff_sol_and_gt_two`. For example, at $n=2$ the triple $(1,2,2)$ works, while any strictly increasing positive triple has reciprocal sum at most $1+1/2+1/3<2$. The distinction still matters for counting solutions.

There is a stronger classification. For any positive $n$, these three conditions are equivalent.

1. A triple for $4/n$ has two equal denominators.
2. Two positive unit fractions sum to $4/n$.
3. Either $2\mid n$ or a prime $p\mid n$ satisfies $p\equiv3\pmod4$.

See `ESC.repeated_iff_twoTerms`, `ESC.twoTerms_iff_factor` and `ESC.repeated_iff_factor`. Thus **every** solution for a prime congruent to one modulo four already has distinct denominators. This covers all six outstanding prime classes modulo 840. It gives no existence result on those classes. Composite inputs require more care. For instance $2009=7^2\cdot41$ admits a repeat even though $2009\equiv1\pmod4$.

## Argument

Starting with $4/n=1/x+2/y$ gives $4xy=n(2x+y)$. Odd $n$ forces $y$ even, and then $2/y=1/(y/2)$. For even $n$ use two copies of $1/(n/2)$. Conversely, $1/b$ is the sum of two copies of $1/(2b)$.

Given a two-term representation with denominators $a\le b$ and $n>2$, we have $b>1$. Replace $1/b$ by $1/(b+1)+1/(b(b+1))$. The three denominators now strictly increase. A triple without any repeats can simply be sorted. This proves `ESC.strict_of_sol`.

For the factor criterion, a prime divisor $p\equiv3\pmod4$ gives the two denominators $a=(p+1)/4$ and $pa$ for $4/p$. Multiply both by $n/p$. Conversely, every integer congruent to three modulo four has a prime factor of that same class, by stripping off prime factors congruent to one. This settles necessity for $n\equiv3\pmod4$. When $n\equiv1\pmod4$, the identity

$$
(4a-n)(4b-n)=n^2
$$

supplies the factor $4a-n\equiv3\pmod4$ of $n^2$, and its prime factor congruent to three must divide $n$. Lean obtains the divisibility directly from $(4a-n)b=na$.

## Sources and proof status

- [Ionascu and Wilson, Theorem 1.1](https://arxiv.org/abs/1001.1100) states a general two-term criterion for reduced fractions and gives the example $2009$. The local proof specializes to numerator four and links the result to repeated triples.
- [Adeel-19U, Distinct.lean](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d74577bf5fb81ad1e1a9e733e5376aff732df72/ErdosStraus/Distinct.lean#L194) already states the equivalence for $n\ge3$. Its proof handles an odd repeated denominator by analyzing collisions. The parity argument above eliminates that case at the outset. [ProjectThreefold](https://github.com/ProjectThreefold/ErdosStrausMordell/blob/a906bcd205d050bc5f53e3304566fca2fab014bc/README.md#L39) also uses the split of a unit fraction for strict witnesses.
- [Formal Conjectures issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952) links an attempted full proof. The [linked Lean source at the reviewed revision](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L754) still assumes `good_divisor_exists` on the primes left after its additional filters. The [AI campaign's issue comment](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5468581229) flags that assumption. The [subsequent triage note](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5573578077) concerns inclusion of the problem statement. The distinctness equivalence does nothing to supply the missing divisor.
- The local module imports only `ESC.Basic`. Lean 4.36.0 checked the file. The axiom reports for `sol_iff_strict`, `strict_iff_sol_and_gt_two`, `repeated_iff_factor`, and `no_repeated_prime_one_mod_four` contain only `propext`, `Classical.choice`, and `Quot.sound`. External repositories were inspected as references.
