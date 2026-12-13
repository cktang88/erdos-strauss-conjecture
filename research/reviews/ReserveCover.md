# Review of the two reserved factors

**Pass.** I checked [ReserveCover](../../ESC/ReserveCover.lean) at SHA-256 prefix 4bdc90a5b961. Local Lean axiom checks gave only propext and Quot.sound for select, plus Classical.choice for force and example9601. The character application and additional examples below are paper calculations.

## Ambient set and disjointness

Let $p$ be a Mordell prime, $\chi(a)=(a/p)$, $0<u<p$, $k>0$, $(u,k)=1$, $\chi(k)=\chi(u)=1$. Put $M=4uk$, $F=kp+u$. All odd divisors of $F$ are units modulo $M$, since $(F,k)=(F,u)=1$. On the unit group let $\psi(x)=(-uk/x)$ for odd positive representatives. Quadratic reciprocity makes this a character modulo $M$. Each odd prime factor of $uk$ contributes a symbol modulo that prime and a sign modulo 4. A factor of 2 needs modulus 8, which divides $M$ when needed. At $x\equiv-1\bmod M$ the positive numerator $uk$ contributes $+1$ by reciprocity and the factor $-1$ contributes $-1$. Thus $H=\ker\psi$ has size $\varphi(M)/2$.

For every odd $d\mid F$, reciprocity and $k^2p\equiv-uk\bmod d$ give
$$
\chi(d)=(p/d)=(-uk/d)=\psi(d).
$$
Also $\psi(p)=\chi(-uk)=1$. Let $\ell,r$ be prime nonresidues with $\ell r\mid F$, and $A$ the odd part of $F/(\ell r)$. Both primes are odd, and $\chi(A)=1$ since $\chi(F)=\chi(u)=1$ and $\chi(2)=1$. Thus the set $D$ of residues of divisors $d\mid A$ with $\chi(d)=1$ lies in $H$. For $z\in\{1,p\}$ and $f\in\{\ell,r\}$ both $-z/f$ and $-Af/z$ belong to $H$ as well. All divisions here are in the unit group.

An intersection of $D$ with these targets $B$ gives $y=fd$ or $y=f(A/d)$ dividing $F$ with $M\mid y+z$. The second expression uses cancellation by the unit $d$. The [sieve construction](../../ESC/TypeII.lean) yields a solution in either case. Thus failure of the sieve at this pair implies disjointness, as does global failure. Failure of QuickII alone excludes the $z=1$ tests by [Linear.quick_of_divisor](../../ESC/Linear.lean). It leaves the $z=p$ tests as the desired construction.

The Lean statement permits arbitrary finite sets of naturals and requires actual subset and size proofs. For the group interpretation use canonical residues throughout and count distinct values. Duplicated targets, including coincident prime factors, give no extra cardinality.

## The strict count at 9601

I independently checked primality, factorization, Euler signs and the Jacobi kernel. Here $p\bmod840=361$, $(u,k)=(1,14)$, $M=56$, $F=134415=29\cdot103\cdot45$. Both primes have negative sign and every divisor of $45$ has positive sign. The computed $H,D$ agree with the file. The table gives all targets and all corresponding successful $y$.

| $z$ | $f$ | $-z/f$ | $-Af/z$ | $y$ |
|---|---|---|---|---|
| 1 | 29 | 27 | 39 | none |
| 1 | 103 | 25 | 13 | none |
| $p$ | 29 | 3 | 15 | 87 |
| $p$ | 103 | 9 | 5 | 927 |

Since $|D|=6$ and $|H|=12$, any seven of the eight targets suffice by this count. **No individual orientation is indispensable.** Dropping both orientations for any single $(z,f)$ leaves equality at six targets. Fixing a single factor, a single branch, or one orientation throughout leaves just four. Both orientations of any one hit represent the same $y$ via complementary divisors. They improve the count without giving independent hits.

## An exact second test at a fixed pair

Use the other character class too. Let $D_-$ consist of the residues of the positive integers $d\mid A$ with $\chi(d)=-1$. Take $B_-$ from the same formulas with $f\in\{1,\ell r\}$. These sets lie in the opposite coset $\psi=-1$. The same Lean force theorem applies with labels $1,\ell r$ since both $A$ and $\ell r A$ divide $F$.

The sieve at the fixed $(u,k)$ succeeds **if and only if**
$$
D\cap B\ne\varnothing\quad\text{or}\quad D_-\cap B_-\ne\varnothing.
$$
Indeed any hit is odd and factors as $y=fd$ with $d\mid A$ by assigning zero, one or two of the specified prime copies to $y$. This works with multiplicity even if $\ell=r$. The sign of $y$ is $\psi(-z)=-1$, so taking one copy forces $\chi(d)=1$ and taking zero or two forces $\chi(d)=-1$. These give the direct targets. The converse in either coset follows by the same divisor selection. This equivalence concerns intersections, while the strict cardinality tests remain sufficient.

For a concrete separation take $p=4561$, $(u,k)=(1,36)$, $M=144$, $F=164197=11^2\cdot23\cdot59$. All three primes have negative sign. Fix $\ell=11,r=23$, so $A=649$ and $D=\{1,73\}$. The eight first-test entries reduce to $13,61,25,49,109,109,121,97$. None lies in $D$. Enumerating the divisors of $F$ gives the unique pair $(y,z)=(2783,4561)$, with $y=(11\cdot23)11$ and $y+p=51\cdot144$. This uses $D_-=\{11,59\}$ and $f=\ell r$. The separation is for these fixed reserved copies. It establishes no obstruction to changing them or to the conjecture.

If the reserved primes can be reselected, every hit gives the first intersection for some choice. Both $y$ and $F/y$ have negative sign. Choose a negative prime from each, with multiplicity. Removing the first from $y$ gives a positive-character divisor of the new odd remainder. Thus the second coset matters for fixed allocations and for counting, while a search over all prime pairs already detects every hit at this $(u,k)$.
