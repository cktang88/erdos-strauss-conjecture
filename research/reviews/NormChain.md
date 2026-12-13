# Independent review of target chains

**Pass.** I replayed [NormChain.lean](../../ESC/NormChain.lean) and checked [the note](../NormChain.md) at SHA-256 prefixes ad5897e912a5 and a0eaaf6b3e48. All eleven public theorem axiom reports use subsets of propext, Classical.choice and Quot.sound.

## Logical scope

A target specifies divisibility and a congruence. Target.sol adds positivity of $p,d,u$ and coprimality of $p$ with $m=4du$. It applies to composite inputs. The gap bound additionally requires Core, failure of First and a strictly ordered complementary pair. Its use of [ordered_root](../../ESC/Unitary.lean) is before any primitive reduction. That order matters because replacing $d$ by a normalized multiplier could change the bound.

From $s+p=ma$, $w+p=mv$ we get $s+w+2p=m(a+v)=Bt$ with $B=mu$. The strict inequality $t<s$ follows from $t^2\le4da^2=ts-1$. Their common class 3 modulo 4 gives $t+4\le s$. For two comparable targets $s,sr$, write $N=srz$. Taking the smaller of $s,z$ and its own complement is valid even if $s=z$, since $r>1$. For that smaller factor $b$, the bound gives
$$
(r+1)b+2p+4B\le Bb,
$$
hence $r+1<B$. This strict bound and the quotient residue force $r=1+mk$ with $0<k<u$. The identity $kp^2+ru=u+kN$ then yields the stated congruence. Conversely, the congruence alone only tests $r\mid N$ since $\gcd(k,r)=1$. It need not supply a starting target.

The chain theorems conclude First under Core, with the stated positivity and coprimality. A single target already supplies Sol. The role of the extra conditions is to locate a solution in the fixed branch. In particular, an identity-class prime dividing the norm gives no conclusion on its own.

## Independent arithmetic checks

For $p=321268081$ I checked primality, the full factorization of $p^2+176$ and all four targets in the note. The two smaller targets give $t=21337035,20797199$. The respective gap margins $Bs-(s+w+2p+4B)$ are 2143988352 and 2429021760. The four early exclusions hold. I tested the dual and fixed conditions at indices 1 through 6. Both first succeed at 6 with divisor 9. Thus the example cannot certify compatibility with Core.

I independently regenerated the cohort via SymPy prime enumeration and product sets for the early offsets, then enumerated positive divisors of each norm. Of 668 matches, 109 had a comparable pair and exactly 37 had an identity-class prime. All 37 had a comparable pair. I obtained 569 cases with $t>s$ and 99 with $t<s$ at the smallest target. At $p=234361,q=11$, the norm is $3^2\cdot5\cdot863\cdot1414319$. Its targets are $863,38835,1414319,63644355$, confirming the composite quotient 45.

On the 68 misses at 11, I independently obtained the following counts.

| $u$ | Target | Comparable | Congruence | Target and congruence |
|---:|---:|---:|---:|---:|
| 2 | 16 | 2 | 2 | 1 |
| 3 | 6 | 1 | 0 | 0 |
| 4 | 16 | 2 | 3 | 1 |
| 5 | 14 | 0 | 0 | 0 |

## A paper corollary for general multipliers

With Core, failure of First, the positivity and coprimality assumptions above, and at least one target, **at most one prime occurrence in $N$ can equal 1 modulo $m$**, counting multiplicity. Split $N=sw$ into complementary targets. Two such occurrences on one side can be removed one after another, giving three strictly comparable targets. One on each side gives $s/r_1\mid s\mid sr_2$ with both steps strict. Either arrangement contradicts first_of_three. At $u=1$ even one such occurrence is excluded by first_of_identity_prime.
