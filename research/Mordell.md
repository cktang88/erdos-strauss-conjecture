# Exact tests for the first three denominators

Theorem `ESC.thirdResidual_iff_no_small_offset` in [Mordell.lean](../ESC/Mordell.lean) says that for every positive integer $n$, the following four conditions hold together **if and only if** there is no solution with one denominator in
$\{\lfloor n/4\rfloor+1,\lfloor n/4\rfloor+2,\lfloor n/4\rfloor+3\}$.

1. The residue of $n$ modulo 840 belongs to $\{1,121,169,289,361,529\}$.
2. Every divisor of $n(n+3)/4$ is 1 modulo 3.
3. Every divisor of $n(n+7)/4$ is 1, 2 or 4 modulo 7.
4. The set of divisor residues of $b=n(n+11)/12$ modulo 11 fits inside **one** of
   $\{1,3,4,5,9\},\{1,2,4\},\{1,3,6\},\{1,2,6\}$.

The first condition guarantees integrality of the other three inputs. The fourth condition requires a single set containing every divisor residue. Testing the prime factors individually against the union loses information. The theorem includes composite inputs. It concerns the order-free equation with repetitions allowed.

## Proof

Write $4x=n+t$ and $B=nx$. The two remaining fractions must give $t/B$. If $u,v\mid B$ and $u+v=tm$, use $y=mB/u$, $z=mB/v$. Conversely a solution gives $(ty-B)(tz-B)=B^2$ with positive factors. Write $ty-B=uv$ for divisors of $B$ and $B=vw$. Then $t\mid v(u+w)$. For prime $t$, either $(u,w)$ works or $t\mid v$ and $(t,t)$ works. This is `atOffset_iff_pair_of_prime`.

* For $n$ congruent to 3, 2 or 0 modulo 4 use offsets 1, 2 or 4 with pairs $(1,1),(1,1),(2,2)$, respectively. For $n\equiv1\pmod4$ the first offset is 3. A divisor of $B$ in class 0 or 2 pairs with itself or 1 respectively. Failure forces all divisors to be 1 modulo 3, so $x$ is odd and $n\equiv1\pmod8$.
* At offset 7 the denominator $x$ is now even. A divisor in class 0, 6 or 5 pairs with itself, 1 or 2. For a divisor $d\equiv3\pmod7$, use $(2,d/2)$ if even and $(1,2d)$ if odd. Conversely no two residues from $\{1,2,4\}$ sum to zero. The two tests force $n\equiv 1\pmod{24}$ and $n\equiv1,2,4\pmod7$. Also 5 divides none of $n,(n+3)/4,(n+7)/4$, so $n\equiv\pm1\pmod5$. Combining these restrictions gives exactly Mordell's six residues. This proves `earlyResidual_iff_no_small_offset`.
* At offset 11, $B=3b$. Every divisor of $B$ is $d$ or $3d$ for a divisor $d\mid b$. Failure is equivalent to excluding 0 modulo 11 from all three sums $a+c,3a+c,a+3c$ for every pair of divisor residues $a,c$ of $b$. Testing against 1 and against itself leaves only $1,2,3,4,5,6,9$. If neither 2 nor 6 occurs, this leaves the squares. If just 2 occurs, testing against 2 leaves $1,2,4$. If just 6 occurs, testing against 6 leaves $1,3,6$. If both occur, the possible residues are $1,2,6$. Each of these four lists passes every pair test. Lean checks the eleven rows and the within-list comparisons by reduction.

## What still survives

These examples pass all four tests. The final columns give a later solution certificate, verified separately by integer arithmetic. With $x=(n+t)/4$, both $u,v$ divide $nx$ and $t\mid u+v$.

| $n$ | Divisor residues of $b$ modulo 11 | $t$ | $(u,v)$ |
|---:|---|---:|---|
| 2689 | 1,3,4,5,9 | 15 | (1,69914) |
| 1201 | 1,2,4 | 23 | (1,10809) |
| 31081 | 1,3,6 | 15 | (1,299) |
| 141241 | 1,2,6 | 19 | (5,7063) |

Thus excluding any one of the four sets as intrinsically impossible would be invalid. A productive next step is to exploit the exceptional three-element sets, whose lack of multiplicative closure constrains *simultaneous* prime factors of $b$, to derive a witness at another offset. The all-square case would still require a separate argument.

## Literature and code reviewed on December 11, 2026

* L. J. Mordell, *Diophantine Equations*, 1969, pp. 287–290. [Ionascu and Wilson](https://arxiv.org/abs/1001.1100) extend the modular sieve. [Elsholtz and Tao](https://arxiv.org/abs/1107.1010), especially Sections 6 and 10, explain the obstruction to universal polynomial covers. [Ventas](https://arxiv.org/abs/2610.41027) studies inversion symmetries of the six classes at fixed cutoffs.
* [ProjectThreefold](https://github.com/ProjectThreefold/ErdosStrausMordell/blob/main/ErdosStrausMordell/Basic.lean) gives an AI-assisted distinct-denominator proof of the 840 reduction. [EuclidProofs](https://github.com/EuclidProofs/erdos-straus-lean4/blob/main/EuclidsMath/ErdosStraus.lean) treats the order-free equation. [Adeel-19U](https://github.com/Adeel-19U/erdos-straus-lean) reports substantially larger certified sieves. [ErdosTrackA](https://github.com/xapqrt/erdos-tracka) formalizes polynomial obstruction results. These projects motivate using actual divisor support in the surviving classes.
* [Di Vito, Theorem 4.5 and Proposition 4.1](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/main/PAPER.md) and [its Lean companion](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/main/egyptlean/Egyptlean/Basic.lean) give the sharp two-denominator Mordell bound for primes, the exact first-offset test and Rav's pair criterion. The module here develops a joint equivalence through the third denominator in the project's cleared equation.
* [Bebeshin, Section 3](https://doi.org/10.5281/zenodo.24603678) analyzes $(p+11)/4$ for selected residue classes and a restriction on the squarefree part of the divisor. [RakTikoo](https://github.com/RakTikoo/erdos-straus-certified-results) discusses the all-square class at the same offset. Our four-list test addresses unrestricted divisor pairs. No priority claim is made.

The external code supplied context. The local proofs were written and checked here. The audit of `thirdResidual_iff_no_small_offset` and `sol_of_not_mordell` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Factor multiplicities at 11

[Eleven.lean](../ESC/Eleven.lean) sharpens the four-list criterion. For $n>0$, $n\equiv1\pmod{12}$, let $b=n(n+11)/12$. The offset fails precisely in the following two cases.

* All divisors of $b$ have residues in $\{1,3,4,5,9\}$ modulo 11.
* $b=qrc$, with primes $q,r$ each congruent to 2 or 6 modulo 11 and every divisor of $c$ congruent to 1. The two primes may coincide.

The first exceptional prime reduces the allowable divisor residues of the remaining quotient to one of two sets of size two. Since $b\equiv n^2\pmod{11}$ and failure excludes residue zero, a second exceptional prime is necessary. It leaves only residue 1. Conversely the factorization gives at most the four residues $1,q,r,qr$ modulo 11, which fit one of the allowed lists. See the [independent proof review and examples](reviews/Eleven.md).

[ElevenExamples.lean](../ESC/ElevenExamples.lean) checks that the three unordered patterns $(2,2),(6,6),(2,6)$ occur at primes 1201, 94441 and 174241 respectively that all fail at 3, 7, 11, 15 and 19. The theorem checks primality and the 15 failures. The factorizations identifying the patterns and later solutions appear in the review. The proof uses factorizations of each prescribed denominator $x$ and tests divisors of $x^2$ by choosing an exponent from 0 to 2 for each prime occurrence in $x$. This avoids scanning long progressions at each example.
