# Review of the splitting-prime reduction

I recompiled [SplitPrime.lean](../../ESC/SplitPrime.lean) at SHA-256 prefix `8349775e5191` and ran [split_prime.py](../../scripts/split_prime.py) at `503a56477fe3`. All eight public theorems passed. `ClassHit.square` uses only `propext`. The others report `propext`, `Classical.choice` and `Quot.sound`. The independent module audit agrees.

## Logic

The minimum runs over all moduli $q\equiv3\pmod4$ admitting a root of $-p$. A prime factor in class 3 inherits that root, so minimality forces primality. The initial supply uses Dirichlet's theorem, reciprocity and $p$ prime. In `bound`, for $p+x^2=qt$ and $2x<q$, an even $x$ gives $t\equiv3\pmod4$, whereas an odd $x$ gives $t\equiv6\pmod8$ and $t/2\equiv3\pmod4$. Thus $t\ge q$ in either case, with $t\ge2q$ in the odd case. In `supply` the even representative of the square root may be $q-x$ rather than $x$. This proves $2i<q$ but does not prove $4i\mid q+1$.

The key identity in `bounded_iff` is that $p+4di^2=qt$, $q+1=4dib$ imply $p+t=4div$ with $i+v=bt$. Interchanging $i,v$ before ordering $q,t$ can change the row. The sufficient bound $3di^2<p$ applies after this reorientation. Both factors must be tested for the final congruence and either may be composite. `ClassHit.square` removes a square factor in one direction only. `complete` pertains to Type II for primes $p\equiv1\pmod{12}$. A class miss leaves the other squarefree coefficients and the Type I problem untouched.

## Computational cross-check

With the default bound I reproduced 11,250 inputs, 3,000 successes at the least prime itself, 7,043 successes somewhere on its row and 11,247 in the square class. For each of the three misses I checked the primality and early exclusions separately. I then enumerated all $i>0$ with $3di^2<p$ and all $q=3,7,11,\ldots$ through $\sqrt{p+4di^2}$ by trial division, testing both factors when $q$ divides. There were no hits at $d=1$. The displayed $d=2$ witnesses have $4di\mid q+1$.

| $p$ | Least splitting row $(i,q,t)$ | Witness $(i,q,t)$ at $d=2$ |
|---|---|---|
| 225289 | $(11,31,7283)$ | $(4,2591,87)$ |
| 291481 | $(3,19,15343)$ | $(5,39,7479)$ |
| 18133369 | $(11,31,584963)$ | $(2,143,126807)$ |

At the third input $(2,464959,39)$ also works. As a further check I ran the two [short rows](../../ESC/Transfer.lean) with excess restricted to $r=dz^2$. For the fixed row at $x=M+j$ the condition $r\mid x^2$ becomes $dz\mid x$ for squarefree $d$. For the dual row replace $x$ by its multiplier. Taking the complementary fixed divisor preserves the squarefree part, since the product is $x^2$. This test also found no square excess and found class 2 in all three cases. The kernel certificate in `countertest` concerns the first prime only.

## What joint failure would require

For $d,i>0$ the companion test is a divisor $Q\mid4pdi^2+1$ with $4di\mid Q+1$. Put $b=(Q+1)/(4di)$. Then
$$4di^2(p+4db^2)=4pdi^2+1+Q(Q+2).$$
Since $\gcd(Q,4di^2)=1$, this gives the original class hit at $b$. The reverse exchange works by the same identity. Thus if both classes miss on a Mordell input, all of the following hold.

* The prime factors of $p+4$ and $4p+1$ are all 1 modulo 4.
* Each of $p+8$ and $8p+1$ is divisible by 3. A prime factor 7 modulo 8 works by itself, and a factor 5 modulo 8 works after multiplication by 3. Hence every prime factor is 1 or 3 modulo 8. These are primitive norms of the form $x^2+2y^2$ by splitting in the Euclidean ring $\mathbb Z[\sqrt{-2}]$. Their gcd is 3 or 9 since it divides 63 and excludes 7.
* The divisors of $p+16$ and $16p+1$ likewise avoid 7 modulo 8, this time by $d=1,i=2$. In each number the prime factors must lie either entirely in classes 1 and 3, or entirely in 1 and 5.

All six elementary restrictions already hold at $225289$. They do not suffice to force a miss. The two-class conjecture is consistent with the tested inputs. I found no universal argument for it.

## A conditional obstruction to bounded indices

Fix any finite list of pairs $(d,i)$, including as many initial indices in both classes as desired. **Assuming Dickson's conjecture**, infinitely many primes pass the same four initial exclusions and miss the list in both directions. This argument is separate from the Lean results. It follows the [affine cofactor method](../Switch.md).

Choose $M$ divisible by 840, all $t(1+t)$ for $t=3,7,11,15$, and all $4di(1+4di^2)$ on the list. Put $p=1+MX$ and ask for simultaneous prime values of
$$
p,\qquad \frac{p+t}{1+t},\qquad \frac{p+4di^2}{1+4di^2},\qquad \frac{4pdi^2+1}{1+4di^2}.
$$
All are positive-slope integral affine forms with constant term 1. Merge duplicates. The remaining forms are nonproportional and $X=0$ certifies admissibility at every prime.

For large simultaneous prime values every new quotient equals 1 modulo its corresponding $t$ or $4di$. Thus the tested divisor residues are those at $p=1$. At an early offset $t=4h-1$, the divisors of $h^2$ have Jacobi symbol 1 modulo $t$, whereas the two forbidden classes $-h,-1/4$ have symbol $-1$. For either norm label, a divisor $Q\mid1+4di^2$ with $4di\mid Q+1$ would imply $(d/Q)=1$ by [jacobi_of_neg_one](../../ESC/SieveDepth.lean), yet $4di^2\equiv-1\bmod Q$ implies $(d/Q)=-1$. So every listed row fails.

This obstructs a proof using a fixed menu of indices on either side. It does not obstruct the full two-class claim, where both indices may grow with $p$. A more informative next step is to use the common primitive norm conditions together with the two varying indices.
