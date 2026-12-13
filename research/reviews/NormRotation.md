# Review of the rotated coordinates

I compiled [NormRotation.lean](../../ESC/NormRotation.lean) at SHA-256 prefix 2dab4ed16144. All nine public theorems reported only propext, Classical.choice and Quot.sound. The aggregate searches and further deductions in this review are outside Lean.

## Scope of the checked implications

For $V_h=(h^2-D)E+2hU$ the identity $EV_h+U^2+DE^2=(hE+U)^2$ is exact under $D<h^2$. If $hE+U$ vanished modulo $p$, then $(h^2+D)E^2$ would too, which the size and sign hypotheses exclude. The collision identity
$$
hV_k-kV_h=(k-h)(hk+D)E
$$
requires the hypothesis $q\nmid E$ to cancel the final factor modulo a prime $q$. In **triple**, primitivity and $q\nmid2h$ give that hypothesis for the new negative primes. At $h=3,5$ the removed multipliers are 2 and 10, both below the smallest possible negative prime. The two new primes cannot coincide, as neither divides 2 or 20.

The existence statement **available** supplies a prime $E<p$ and $U<p$ by choosing one of two opposite roots. A prime $E$ cannot divide both representatives, as their sum is $p$. This step does not require the mixed forms at five, an explicit least nonresidue, or failure of QuickII. The theorem gives no bound $4q<p$ for the rotated prime factors, no divisor of a target norm and no reflected hit at general $p$.

## Seven distinct negative primes on paper

In fact take *any* primitive $E,U$ in **triple**. The five numbers
$$
E,\quad |2E\pm U|,\quad |2E\pm3U|
$$
can be augmented to seven by the following choice.

* If $11\mid U$, add $|E\pm4U|$.
* Otherwise add $|22E\pm3U|$.

Every number has negative character. Multiply each signed linear form by $E$ and use $U^2\equiv-5E^2\bmod p$. The four pairs arise from
$$
\begin{aligned}
(5E\pm U)^2 &\equiv 10E(2E\pm U),\\
(3E\pm U)^2 &\equiv 2E(2E\pm3U),\\
(2E\pm U)^2 &\equiv -E(E\mp4U),\\
(E\pm3U)^2 &\equiv -2E(22E\mp3U).
\end{aligned}
$$
The scalars and $-1$ have positive character at a Mordell prime. None of the four squares can vanish. For $(aE\pm bU)^2$, vanishing would imply $p\mid a^2+5b^2$, here respectively $30,14,9,46$, all with prime factors below $p$.

If a prime divides two linear forms it divides the determinant of their coefficient rows, by $\gcd(E,U)=1$. For the first five rows, the absolute determinants are supported on 2 and 3. With $E\pm4U$ the new determinants have absolute values among $4,5,7,8,9,11$. With $22E\pm3U$ they are among $3,16,28,60,72,132$. The only possible negative prime in either list is 11. Neither added form can be divisible by 11 in its chosen branch. Thus **any** choices of negative prime factors from the seven numbers are pairwise distinct. This strengthens supply, with no conclusion about which factors give solutions.

## Reconstructing both inputs

I tested primality by trial division and enumerated $n=x^2+5y^2$ by $0\le y\le\lfloor\sqrt{n/5}\rfloor$ and an integer square test. For each $p=r^2+5s^2$, take both choices
$$
(E,U)=(|ry\pm sx|,|rx\mp5sy|)
$$
for each representation of $n=A,B$ from [GapStrategy](../GapStrategy.md). The paired signs matter. The identity $U^2+5E^2=pn$ holds in all twelve pairs and each gcd is 1.

| $p$ | $(r,s)$ | Representations of $A$ | Representations of $B$ |
|---:|---:|---|---|
| 51769 | $(118,87)$ | $(32,39)$ | $(169,54),(164,57)$ |
| 1194769 | $(863,300)$ | $(443,24),(178,183)$ | $(994,39)$ |

At 51769 both coordinates have negative character for all six pairs. At 1194769 the four pairs from $A$ have positive $E$ character and negative $U$ character, with the two signs reversed on $B$. This agrees with the [individual sign calculation](GapStrategy.md), since $(U/E)^2=-5$ in the prime field. In particular:

* At 51769 the difference on $A$ gives $(E,U)=(1818,20741)$, $2E+U=24377=19\cdot1283$. Only 19 is negative. I reproduced the reflected witness $(W,s,r)=(682,63,232562)$ and a norm hit $(d,u,s)=(19,26,1583)$.
* At 1194769 the difference on $B$ gives $(264543,916322)$, $2E+3U=3278052=36\cdot23\cdot37\cdot107$. All three large primes are negative. I reproduced the displayed one-copy witnesses for 23, 37 and 107. Norm hits include $(23,52,1231)$, $(37,1,479)$ and $(107,4,207)$.

## Exhausting the original labels

The six original negative primes at 1194769 are $83,241,563,809,60443,346309$. For each I checked $p<4qW<2p$, $s=4qW-p$, $r\mid W^2$ and $s\mid4qr+1$. None of the 201002 divisor tests succeeds. This concerns the [reflected condition](../ReflectMark.md) at exponent one. At 51769 the original prime 131 **does** pass that test, at $(102,1679,612)$. Its corresponding norm coefficient $2227=131\cdot17$ uses the additional prime 17.

At **both** inputs even unlimited powers of all primes appearing in the original coordinates fail to provide a negative coefficient in the exact [norm test](../NormDivisor.md). Here all twelve coordinates per prime are allowed together. I computed the following counts using Euler's criterion.

| $p$ | Negative $d<p/4$ dividing at least one coordinate | Negative $d<p/4$ from unlimited products | $(d,u)$ tested for unlimited products | Progression members checked |
|---:|---:|---:|---:|---:|
| 51769 | 40 | 342 | 2368 | 8767 |
| 1194769 | 19 | 463 | 20148 | 132382 |

To reproduce the larger search use the six pairs above as input. Powers through 19 suffice since $2^{20}>p/4$. For $m=4du<p$ and $N=p^2+mu$, either complementary divisor has residue $-p\bmod m$ if the other does, by invertibility of $p$. This proves that testing the progression only through $\sqrt N$ is exhaustive.

~~~python
from math import isqrt
from sympy import factorint

def check(p, pairs):
    primes = {q for pair in pairs for c in pair for q in factorint(c)}
    ds = [1]
    for q in primes:
        ds = [d*q**j for d in ds for j in range(20) if 4*d*q**j < p]
    ds = [d for d in ds if pow(d,p//2,p)==p-1]
    rows = terms = 0
    for d in ds:
        for u in range(1,(p-1)//(4*d)+1):
            rows += 1
            m = 4*d*u
            N = p*p+m*u
            for s in range(-p%m,isqrt(N)+1,m):
                terms += 1
                assert N%s
    return len(ds), rows, terms
~~~

Neither input passes the full exclusion. Both have their first Type II hit at index 5, with fixed divisors 11 and 3479 respectively. The examples separate methods for finding useful labels. They provide no proof for a prime where all Type II tests fail.
