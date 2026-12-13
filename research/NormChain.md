# Chains of divisors in the target class

[Lean proofs](../ESC/NormChain.lean) · [Norm criterion](NormDivisor.md) · [Original paper argument](reviews/NormDivisor.md)

Write $m=4du$, $B=mu$ and $N=p^2+B$. A target is a positive divisor $s$ of $N$ congruent to $-p$ modulo $m$. Throughout, $p,d,u$ are positive and $\gcd(p,m)=1$. A single target gives a solution by `Target.sol`, even for composite $p$. It need not be the smallest divisor in its residue class.

## What forces the fixed branch

Under [Core](../ESC/Leaves.lean), two strictly comparable targets already imply First when $u=1$. For every $u$, three distinct targets in a divisibility chain imply First. The stronger test for two targets $s,sr$ with $r>1$ leaves only
$$
r=1+mk,\qquad 0<k<u,\qquad kp^2\equiv u\pmod r
$$
if First fails. In particular at $u=2$ the only possible ratio is $8d+1$ and it requires $p^2\equiv2\pmod{8d+1}$.

To see this take complementary targets $s<w$. Write $s+p=ma$ and $w+p=mv$. The [decoder](../ESC/NormDivisor.lean) gives $a+v=tu$ and $pt+1=4dav$. If First fails, [ordered_root](../ESC/Unitary.lean) applies directly to $a<v$, so $t^2\le4da^2<4da^2+1=st$. Both $s$ and $t$ are 3 modulo 4. Thus `gap` gives
$$
s+w+2p+4B=B(t+4)\le Bs.
$$

Now write $N=srz$ where $s,sr$ are targets. Then $z,rz$ are targets as well. Apply the bound to the smaller of $s,z$ and its own complement. The larger factor is at least $r$ times the smaller, so $r+1<B$. Cancelling $p$ modulo $m$ gives $r=1+mk$ for $0<k<u$. The congruence follows from $kp^2+ru=u+kN$. Two strict steps each have ratio at least $m+1$, whose square exceeds $B$. This proves the chain bound. A prime $1\bmod m$ dividing $N$ can be removed from at least one of a complementary pair of targets to produce comparable targets. At $u=1$ this forces First by `first_of_identity_prime`. It still needs a starting target.

## Local boundary at $u=2$

At $p=321268081,d=11,u=2$ the norm factors as
$$
3\cdot23\cdot89\cdot251\cdot133541\cdot501427.
$$
Its four targets modulo 88 are $33518791,34598463,2983172399,3079263207$. Multiplication by 89 takes each of the first two to the corresponding one of the last two. The decoded offsets for the first two are $21337035,20797199$. Both pass the strengthened gap. Lean checks the first divisibility step, both numerical inequalities and the solution. Factor enumeration and primality here are numerical checks. This example survives the four early exclusions but admits Type II at index 6 with divisor 9, so it does not satisfy Core. The inequality alone cannot exclude $k=u-1$.

## Consequences in the finite survey

I reran the [safe-prime sample](SafePrime.md). Among 668 matching $(p,q)$ at $u=1$, 109 contain two comparable targets, of which just 37 have a prime factor equal to 1 modulo $4q$. For instance at $p=234361,q=11$ the quotient from 863 to 38835 is 45, with neither 3 nor 5 in the identity class. At 569 of the 668 matches the smallest target has decoded $t>s$. At the other 99 it has $t<s$. These comparisons are local. The sample was selected before imposing Core.

Of the 68 misses at $q=11$, the following table keeps $d=11$ and changes $u$. The congruence column counts inputs with **some** $0<k<u$ passing the ratio congruence. A comparable pair may fail this test when the fixed branch or a prior exclusion is available.

| $u$ | Inputs with target | With comparable targets | With congruence | With target and congruence |
|---:|---:|---:|---:|---:|
| 2 | 16 | 2 | 2 | 1 |
| 3 | 6 | 1 | 0 | 0 |
| 4 | 16 | 2 | 3 | 1 |
| 5 | 14 | 0 | 0 | 0 |

For reproducibility use the prime loop and exclusions of [safe_prime.survey](../scripts/safe_prime.py). At each eligible pair evaluate the following with its imported factorization functions. For the second table retain the primes with $q=11$ and empty $S$ at $u=1$, and reevaluate at each new $u$.

~~~python
m = 4*q*u
N = p*p + m*u
f = factorint(N)
S = sorted(s for s in divisors(f) if (s+p) % m == 0)
pair = any(y % x == 0 for x in S for y in S if x < y)
identity = any(r % m == 1 for r in f)
congruence = any((k*p*p-u) % (m*k+1) == 0 for k in range(1,u))
if S:
    t = (S[0]+S[-1]+2*p)//(m*u)
~~~

These tests restrict witnesses already found. They do not force the existence of a divisor in the required residue class. To use them for discovery one would need to force comparable targets independently, or pass an obstruction at one norm to a different norm.

## Source check

The December 12 Chicago refresh found [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) still first by update time for the exact ASCII arXiv query. [Fixed-denominator completions](https://doi.org/10.5281/zenodo.24885065) studies growth modulo a stabilizer. [Hopkins's enumeration](https://github.com/jeffmhopkins/Erd-s-Straus-attack/blob/2a9f474f3a1f2800c694fcea8e70b32bf16e201a/src/erdos_straus/branch_enum.py) uses antichains of maximal failing supports under inclusion. Here the order is divisibility of actual successful factors. I checked the updated [Adeel Lean summary](https://github.com/Adeel-19U/erdos-straus-lean/tree/62c6a467e2c50da86b65e09d205042ab1ec75b9b), [Pasky research status](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/STATUS.md), [DeepMind divisor definitions](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/Diophantine/ErdosStraus/Defs.lean) and a [finite sieve notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). No external theorem or analytic hypothesis is used here.
