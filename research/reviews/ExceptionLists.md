# Referee check of the exceptions modulo 44

**Pass.** I replayed [ExceptionLists.lean](../../ESC/ExceptionLists.lean) and compared it with [the note](../ExceptionLists.md), SHA-256 prefixes `250c38bdc9ba` and `2983d12f8823`. The four public declarations use only subsets of `propext` and `Quot.sound`.

## Independent enumeration

I started from the four divisors of 15 and extended nondecreasing residue lists over $G\setminus\{1\}$. On appending $r$, I took the union of the current support with its multiple by $r$, stopping a path as soon as it hit the target. The only infinite branch can be removed at the singleton $[23]$ for target 31. Its support is
$$
\{1,3,5,15,23,25,27,37\}.
$$
Multiplication by 23 permutes it. Every other nonidentity entry adds 31. Thus an avoiding list with a 23 cannot contain any other nonidentity residue, by permutation. After this branch was removed the search terminated with 24 states at 27 and 18 at 31, counting the empty lists. Filtering by $15\prod r\equiv T^2\pmod{44}$ gave exactly the eight and six named lists. The removed branch contributes all odd positive lengths since 23 has order two and $15\cdot23\equiv31^2$.

## Assumptions and controls

* **Necessity.** The group and product hypotheses are substantive. For $T=27$, the primes $7,17$ give the correct total, but none of the divisors of $15\cdot7\cdot17$ attains 27. Both entries fall outside the alphabet. For $T=31$, two copies of 23 miss but fail the total congruence.
* **Sufficiency.** No group or total hypothesis is needed once an exceptional normalized list is supplied. Each actual prime is selectable once per occurrence. `Nat.dvd_mul` allows overlap with 15. For example, $15\cdot3\cdot141233$ uses two copies of 3 and normalizes the quotient list to $[3,37]$. Prime factors $1\bmod44$ such as 89 change neither the product residue nor support, at any multiplicity.
* Primality cannot be dropped indiscriminately. The list $[31,837]$ would normalize to the exception $[31]$ at 27 since $837\equiv1\pmod{44}$. But $27\mid837$, supplying a hit. This explains why deleting an **entire composite** in the identity class is invalid.

The result certifies failure at a specified target for $15\prod r$. To apply it to a prime $p$, the factorization and hypotheses for $p^2+44$ must still be supplied. It does not imply failure at other norms or offsets.
