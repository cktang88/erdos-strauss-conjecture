# Exact simultaneous normalization of the two seed forms

Paper calculation, December 13. The unrestricted lift can force both seed incidences and remove every extraneous factor of three trial norms at once. It leaves the required divisor of the norm wholly undetermined.

## What a lift can force

Let $p$ be a Mordell prime, $E$ the least positive quadratic nonresidue and $U^2+5E^2\equiv0\bmod p$ with $0<U<p$. Here $E$ is prime by minimality and $E\ge11$. Fix a row
$$
0<s<p,\quad 3\nmid s,\quad p+s=4K=4qW,\quad h\mid q,\quad N_v=p^2+4qv,\quad v\in\{1,2,3\}
$$
with positive parameters. The label $h$ may equal the entire composite trial multiplier $q$. No norm hit is assumed.

There exist $e=E+jp$, $V=U+kp>e$ with $j,k\ge0$, $\gcd(e,V)=1$, $s\mid V-e$ and $n'=(V^2+5e^2)/p$ coprime to $s$, satisfying
$$
\gcd(3V-2e,K)=h,\qquad
\gcd(V-e,9e^4+qv(n')^2)=\gcd(V-e,N_v)=\gcd(s,N_v)
$$
simultaneously for all three $v$. The representative $e$ preserves the original residue modulo $p$ but may lose minimality. One can insist on $e=E$ **if and only if** $3\nmid h$ and $\gcd(E,sh)=1$.

For necessity with fixed $E$, a prime common to $E$ and $s$ would divide $V$, as would $E$ if $E\mid h$. Also $3\nmid3V-2E$. The exclusion $3\nmid s$ is necessary for the coprime quotient because $pn'\equiv6e^2\bmod s$.

For sufficiency keep $e=E$ when allowed. Otherwise choose a positive $e\equiv E\bmod p$ coprime to $s$ and every prime other than 3 dividing $K$, prescribing $e\equiv3\bmod9$ if $3\mid h$ and $e\equiv1\bmod3$ otherwise. This uses the Chinese remainder theorem since $s,K<p$. Write $V=e+sL$. Require
$$
L\equiv (U-e)s^{-1}\pmod p,\qquad
\gcd(L,3eN_1N_2N_3)=1,\qquad
\gcd(e+3sL,K)=h.
$$
The first residue is nonzero since $U\equiv E\bmod p$ would give $p\mid6E^2$. For each prime $\ell\mid K$ we have $\ell\nmid s$. Put $a=\nu_\ell(h)$.

* If $\ell\ne3$ and $a>0$, prescribe $e+3sL\equiv\ell^a\bmod\ell^{a+1}$. This forces a unit $L$ because $\ell\nmid e$.
* If $\ell\ne3$ and $a=0$, exclude the single root of $e+3sL$ modulo $\ell$. A nonzero choice exists for $\ell>2$. At 2, all $N_v$ are odd. For odd $e$ use even $L$, and for even $e$ use odd $L$.
* At 3 with $3\nmid h$, take $L$ a unit. If $3\mid h$, require $e/3+sL\equiv3^{a-1}\bmod3^a$ for $a\ge2$. For $a=1$ simply require $e/3+sL$ nonzero modulo 3. In either case $L$ can be a unit.

At all other relevant primes take a unit. Combining the local prescriptions gives arbitrarily large $L$. Primitivity follows from $\gcd(e,sL)=1$. Since $p$ is a unit modulo $V-e$ and $pn'\equiv6e^2\bmod V-e$,
$$
p^2(9e^4+qv(n')^2)\equiv9e^4N_v\pmod{V-e}.
$$
Both multiplying factors are units. The two gcd equalities now follow from $\gcd(L,N_v)=1$.

## Rows where all three fail

Take primes $p>294$ satisfying $p\equiv1\bmod840$ and $p\equiv2\bmod11,13$. This is a reduced progression, infinite by Dirichlet. Reciprocity gives $E=11$ and $q=h=13$ a nonresidue. Since $-5$ is a square modulo $p$, either root may be used. Put $s=p-30$. Then $W=(p-15)/26$ is integral and $s$ is coprime to $3E$. All the conclusions hold with $e=E$. Yet
$$
N_v\equiv 4(225+13v)\pmod{s},\qquad 0<225+13v\le264<s.
$$
All three divisibilities fail because $s$ is odd. This rules out forcing a hit at a prescribed row by these lift conditions alone. It uses no Type II exclusion and says nothing against a construction selecting a different row or controlling the size of $L$.

## Arithmetic checks

The columns give the common gcd for each trial. Both examples have $\gcd(3V-2e,K)=q$.

| $p$ | $E$ | $U$ | $q$ | $s$ | $j$ | $k$ | gcds in order |
|---|---|---|---|---|---|---|---|
| 353641 | 11 | 65225 | 13 | 353611 | 0 | 280715 | 1, 1, 1 |
| 21079081 | 31 | 9475737 | 657 | 107 | 2 | 24505 | 1, 1, 107 |

At the second control $73\mid3U-2E$, whereas $657\nmid3(U+kp)-2E$ for every $k$ because $3\mid657$. Lifting both coordinates recovers the full multiplier after the successful row has been selected. The missing step before [rerouting](../ESC/NormReroute.lean) is still the selection of $s$ with $s\mid N_v$.

## Source check

The December 13 arXiv query returned [Trybushnyi v2, December 8](https://arxiv.org/abs/2611.14167v2) on exceptional sets. [Dahan v1](https://arxiv.org/abs/2611.08717v1) studies composite witnesses. The GitHub scan covered CRT and Egyptian fractions, AI, Lean and notebook repositories, including [Pasky's projection and Pell tests](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a), [the depth companion](https://github.com/planicrand/erdos-straus-depth-lean/commit/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8), [the solver](https://github.com/Tne-max/erdos-straus-solver/commit/8184c788e52f606e793a742729b0d5e74fca3420) and [OpenAI's update](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). No external theorem or code from those projects is assumed here.
