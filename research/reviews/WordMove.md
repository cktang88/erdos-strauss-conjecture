# Referee check of the seven-factor test

**Pass.** I replayed [WordMove.lean](../../ESC/WordMove.lean) at SHA-256 prefix `b7876a818f00`. Its three public theorems use only the standard axioms. The enumeration and prime examples below are independent checks of [the note](../WordMove.md), outside Lean.

## Scope of the result

[Pasky, Theorem 4.5](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/DEDEKIND_ES.md#L130-L155) already gives these three denominators for terminal digit $4q$. The case $t=1$ works by the same identity without an interior word. In the local notation $W=st-1$ and $4qWt=pt+W+1$. The divisor condition is also the $d=q,i=1$ case of [GlobalII.rescue](../../ESC/GlobalII.lean). The extra input here is a sharp sufficient factor count proving existence for the specified residue classes. The converse in the note uses $\gcd(p,44)=1$, automatic in both classes. Sharpness concerns the one-copy **direct** target with $r=1$ alone.

## Independent checks

I recursively formed nondecreasing multisets from all 16 units modulo 44 outside $\pm1\bmod11$, retaining every subproduct $x$ including 1. For each such $x$, I rejected a branch if either $tx$ or $tp/(15x)$ was $-1\bmod44$ for any $t\in\{1,3,5,15\}$, using modular inversion. No depth-seven branch survived. At depth six the only survivors were $3^5,17$ in class 13 and $3,13,15^4$ in class 17, with exponents denoting multiplicities. Each fills the stated set and has trivial stabilizer. This checks necessity of the restriction on every further factor, including primes congruent to $\pm1\bmod11$.

Trial division confirmed both sample primes and both factorizations. Their full divisor residues omit 43. The replacement product $49927\cdot3387=169102441+308$ works. For the Dirichlet example, $47^7\equiv31\equiv-13\bmod44$, and the three congruences are compatible unit conditions. At 2521 I found 125 negative multiples of 11 below $p$. The only lengths at most four were the reported length-four words with denominators 22, 33 and 77. The middle-digit example has denominator 1275 and negative sign.

## Conditional extension of sharpness

On paper, **assuming Dickson's conjecture** for two linear forms, each sharp case persists at arbitrarily large primes. Take $(H,R)=(3^5\cdot17,265)$ or $(3\cdot13\cdot59^4,45)$ and set
$$Q=R+616k,\qquad p=15HQ-44.$$
Then $Q\equiv1\bmod44$ and $HQ\equiv27\bmod56$, so $p\equiv361\bmod840$. Both forms are units at the primes dividing 616. At any other prime the two forms omit at most two residue classes of $k$ by divisibility, since the second form can become constant only at a prime where $-44$ is a unit. Thus they are admissible. When both are prime the new $Q$ contributes only the identity class and the six-factor miss persists. The two existing finite counterexamples to a six-factor guarantee are unconditional.
