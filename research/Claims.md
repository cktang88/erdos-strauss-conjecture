# Checking proposed solutions

Reviewed December 11, 2026. [ESC/Claims.lean](../ESC/Claims.lean) proves the results below in the namespace `ESC.Claims`. Each negative result concerns a proposed method. None exhibits an integer with no Egyptian fraction decomposition.

## Two searches can miss the same prime

For **any** fixed loop bound $B$, real exponent $A$, and cutoff $N$, `simultaneous_misses` gives a prime $p>N$ with $p\equiv1\pmod{840}$ satisfying both of the following.

- The two fixed loops in the [Suro-One program, lines 21–46](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/simple_proof.py#L21-L46) miss every witness, and the fallback is incorrect. The published value is $B=1000$.
- The ED2 box of [Dyachenko, v1, Theorem 9.21(I)–(II), p. 28](https://arxiv.org/pdf/2511.07465v1#page=28) is empty. In fact, one can drop all restrictions except the equation, positivity and the two upper bounds on $b,c$.

The prime can depend on $A,B,N$. This leaves room for searches with expanding windows, a small shift with a large cofactor, or other approaches. The theorem makes no assertion about the smallest missed prime.

### Why the rectangle fails

The Python algorithm searches $0\le i,j<B$ with

$$
x=\lceil n/4\rceil+i,\qquad r=4x-n,\qquad
y=\lceil nx/r\rceil+1+j.
$$

A successful cell needs $ry-nx\mid nxy$. For $n\equiv1\pmod4$ set $r=4i+3$ and $D=r(j+2)-(i+1)$. If $n=1+4rDt$ then $x=rDt+i+1$. Expanding gives $nx=(i+1)+rDq$ with $q=t(4x+1)$. Since $0<i+1<r$, the program chooses $y=Dq+j+2$. Consequently

$$
ry-nx=D,\qquad nxy\equiv (i+1)(j+2)\pmod D,
\qquad 0<(i+1)(j+2)<D.
$$

This eliminates the cell. The modulus

$$
M=840\,(4B+3)!\,\big((4B+3)(B+2)\big)!
$$

is divisible by every $4rD$ under consideration. Every positive $n\equiv1\pmod M$ escapes both loops. For odd $n$ the fallback $x=(n+1)/2,y=nx,z=n^2x$ would require $n^2+n-1=0$, which is impossible. The Lean predicate `possible` overestimates success by allowing every input divisible by four and ignoring the code's positivity checks on divisors. The proof refutes even that relaxation. The correspondence to Python is by source inspection. The Lean proof does not execute or verify Python semantics.

[mathlib’s cyclotomic theorem](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/PrimesCongruentOne.lean) supplies arbitrarily large primes in this progression. For a **known solvable** failure, take $a=4M-1$, $n=a^2$, $x=Ma$, $w=Ma^2$. The strictly increasing triple $(x,w+1,w(w+1))$ works, as proved in `missed_solvable`. None of the factorials need to be evaluated.

The same repository's [separate Lean file, line 754](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L754-L764) assumes `good_divisor_exists` for the remaining primes. Its [unconditional reduction](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L1132-L1139) is a different result. The program obstruction does not refute that reduction. Its [header](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L22-L27) cites Dyachenko for the missing step. [Section 11 of the cited paper](https://arxiv.org/pdf/2511.07465v1#page=36) limits the general constructive claim and invokes Proposition 9.25 for the fixed-prime argument. This concern was also raised in [Formal Conjectures issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5468581229).

### A small prime separates the proposed lemmas from actual solvability

The [Suro-One README, Step 3](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/README.md#L124-L128) asks for a divisor of $A^2$ congruent to $-A$ modulo $r$. The [independent review](reviews/Claims.md) supplied the example formalized in `aurora_counterexample`. At $p=1201$, $x=301$, $r=3$, the number $A=px=1201\cdot7\cdot43$ has all prime factors congruent to one modulo three. Every divisor of $A^2$ is consequently one modulo three, whereas $-A$ is two. The triple $(306,15980,172727820)$ works for the same input.

[The later Lemma 3.1](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/README.md#L134-L150) asks for saturation. Reading this as coverage of every **unit** residue already weakens the later wording about all residues. Even this reading fails at 1201. In `no_saturation`, the kernel checks all 300 permitted integral shifts $0<k<p$ with $4\mid p+k$. Write $k=4j+3$ and $x=301+j$. Every divisor of $px$ is either a divisor of $x$ or $p$ times one. Since $x\le600$, each factor pair of $x$ has a member below 25. Checking these pairs finds, for every shift, a missing unit residue below 12. This does not rule out a single desired residue among divisors of $(px)^2$.

### Why the ED2 box fails

The necessary identity $4bc=p\delta+b+c$ with positive integers $b,c,\delta$ forces $p<4bc$. If $b,c\le(\log p)^A$, it implies $p<4(\log p)^{2A}$. This fails for all sufficiently large $p$ by [the growth comparison in mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L362). The proof `no_smallBox` includes this limiting argument in Lean. An ED2 approach must permit at least one coordinate greater than $\sqrt p/2$.

There is also a local obstruction to [Proposition 9.25, p. 29](https://arxiv.org/pdf/2511.07465v1#page=29). Take $g=2$, $b'=1$, $c'=5$. The proposed diagonal step is $g/\gcd(g,b'+c')=1$. The rectangle $[1,2)\times[2,3)$ contains only the integer pair $(1,2)$, whose linear form is $11$, odd. Thus no lattice point lies inside it. A single diagonal translation cannot in general put both coordinates into independently chosen intervals. See `empty_lattice_box`.

## A corrected ED2 parameter and a usable test

The [phase-shift compatibility audit](https://github.com/phase-shift-research/erdos-straus-alpha-audit/blob/a412a0ca0a5de96bf5b46d5237570bddac8bdefc/TECHNICAL_NOTE.md) records the example $p=17,b=2,c=10$. Here $(5,34,170)$ works, $g=\gcd(b,c)=2$, $\alpha=\gcd(g,b/g+c/g)=2$, and $\delta=4$ instead of $\alpha(g/\alpha)^2=2$. The theorem `parameter_mismatch` checks this example. It motivates the following replacement, related to [Elsholtz–Tao, equations (2.13)–(2.22) and Proposition 2.6](https://arxiv.org/pdf/1107.1010#page=14).

**Exact test.** For every prime $p$ and positive $b,c$, put $g=\gcd(b,c)$ and $\alpha=\gcd(g,b/g+c/g)$. Then `ed2_iff` proves

$$
\left(\exists a\ge1,\quad \frac4p=\frac1a+\frac1{bp}+\frac1{cp}\right)
\quad\Longleftrightarrow\quad
4bc=pg\alpha+b+c.
$$

Here is the calculation behind `ed2_delta` and `ed2_iff`.

1. With $t=4bc-b-c>bc$, the equation gives $at=pbc$, hence $a<p$. Primality forces $p\mid t$. Write $t=p\delta$, so $a\delta=bc$.
2. If $p\mid g$, both $b,c\ge p$. Thus $(4a-p)bc=a(b+c)$ gives $p(4a-p)\le2a$. Since $4a-p\ge1$, this implies $p\le2a$, hence $2ap\le2a$, impossible.
3. Since $\delta$ divides $bc$ and $b+c$, it divides $b^2$ and $c^2$, hence $g^2$. As $p$ is coprime to $g$ and $g^2\mid4bc$,

$$
\delta=\gcd(g^2,p\delta)=\gcd(g^2,b+c)=g\alpha.
$$

4. Conversely $g\alpha\mid g^2\mid bc$, so $a=bc/(g\alpha)$ works whenever the test holds.

No square-free hypothesis is needed. The identity fixes a consistency issue and removes the free $\delta$ when checking a pair. It leaves existence of an appropriate pair open.

## Other work checked before formalizing

- [Bradford, v1, p. 4](https://arxiv.org/pdf/2602.11774v1#page=4) explicitly leaves the covering step open just before the references. [DeepMind’s AI formalization](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2602.11774) repairs Proposition 2 and documents that the finite classes miss primes, for example 89 at $k=0$. [tlliuca](https://github.com/tlliuca/erdos-straus-lean) also studies this finite coverage obstruction. These checks leave the infinite family undecided.
- [Liu, December 6, §§3–5](https://doi.org/10.5281/zenodo.24885096) separates restrictions on congruence certificates from a complete decision method on bounded intervals. [xapqrt](https://github.com/xapqrt/erdos-tracka) addresses polynomial and odd-square obstructions. [carlok](https://github.com/carlok/erdos-straus-offset-lean) formalizes transport of offset certificates. Our local calculations address the particular two-loop program and the ED2 bounds directly.
- [Uygun, November 29](https://doi.org/10.5281/zenodo.24650523) studies necessary valuation conditions with $5b-1$ and $5c-1$. Its normalization uses numerator five. It cannot be applied unchanged here.

This is a targeted source audit of the cited versions. The local build and axiom audit cover the local proofs. The [independent review](reviews/Claims.md) separately checks the cited Suro-One Lean file. Other external repositories were inspected as source.
