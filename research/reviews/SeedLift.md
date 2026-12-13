# Referee check of simultaneous lifting

[SeedLift](../SeedLift.md) holds as a paper lemma with the row fixed **before** choosing the lift. The same lift realizes the three gcds. There is no conclusion that any gcd equals the offset.

## Local compatibility

The row makes $s$ odd and gives $(s,K)=1$ since any common prime would divide $p$. Also $q\le K<p$, so $p$ divides none of the $N_v$. The prescribed residue of $L$ modulo $p$ is a unit for either root $U$, since $U\equiv E$ would give $p\mid6E^2$.

The only intersections of conditions requiring care are at primes dividing $K$ which also divide $3eN_1N_2N_3$. Away from 3 a positive required valuation forces $L$ to be a unit. Valuation zero excludes at most one additional residue besides zero. At 2 all three norms are odd, so one may choose $L$ even if $e$ is odd and the desired valuation is zero. If $e$ is even the odd choice works. At 3 with $3\mid h$, the prescription $e\equiv3\pmod9$ makes $e/3$ a unit. For valuation one, choose $sL\equiv e/3\pmod3$. For a larger valuation the prescribed congruence forces $sL\equiv-e/3\pmod3$. Both allow a unit. With fixed $e=E$ the condition $E\mid K$ is harmless when $E\nmid h$, since the excluded root modulo $E$ is then zero. The stated necessity for fixed $E$ follows from primitivity and reduction modulo 3.

As $3e$ and $p$ are units modulo $sL$, the congruence in the note preserves the entire gcd, including prime powers. In particular one can impose a unit $L$ simultaneously at all prime divisors of all three norms even if those norms have overlapping support. This requirement on $L$ is sufficient and can be stronger than the conclusion.

## Infinite family and controls

The progression is $113401\bmod120120$, a unit class. The residues imply $2,3,5,7$ are squares while $11,13$ are nonsquares. For $s=p-30$ one has $s\equiv5\pmod{11}$ and $s\equiv1\pmod3$. The quotient $(p-15)/26$ is integral. Reducing the norm gives $4(225+13v)$, whose factor after 4 is positive and below $s$ for every indicated $v$.

I checked both numerical primes by trial division through their square roots, found $E$ by Euler's criterion and checked the roots, negative multiplier signs and gcds by direct integer arithmetic.

| $p$ | $K$ | $W$ | $L$ | $\gcd(3V-2e,K)$ | Three gcds |
|---|---|---|---|---|---|
| 353641 | 176813 | 13601 | 280739 | 13 | 1, 1, 1 |
| 21079081 | 5269797 | 8021 | 4827198107 | 657 | 1, 1, 107 |

The second control at $(j,k)=(2,24505)$ illustrates the conclusion directly. It has $e\equiv6\pmod9$ and $\gcd(L,N_3)=107$, so it does not illustrate every intermediate CRT prescription. With the same row and root, $(j,k)=(8,11338049)$ gives $e=168632679$, $V=238995662728706$, $L=2233602748561$. This time
$$
e\equiv3\pmod9,\quad 3V-2e\equiv9\pmod{27},\quad
3V-2e\equiv73\pmod{73^2},\quad
\gcd(L,3eK N_1N_2N_3)=1.
$$
The gcd against $K$ remains 657 and all three trial gcds are unchanged. These are integer checks outside Lean.
