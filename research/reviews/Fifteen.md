# Independent review of offset 15

**December 12, 2026 UTC.** I found no gap in [Fifteen.lean](../../ESC/Fifteen.lean) or the [mathematical note](../Fifteen.md). The reviewed SHA-256 prefixes were `f446157b1839` and `e40b45875dc7`. The fixed-denominator theorem excludes one more offset under Type II failure. Existence at a later offset remains open.

## Checking the residue argument

For each of the six Mordell classes, $m=(n+15)/8$ is integral and $b=nm\equiv 2\pmod{15}$. The relevant divisors for the two-fraction remainder come from $(nx)^2$ with $x=2m$. This part works for composites because the factor $n$ is retained in $b$. Every divisor of $b$ is a unit. Multiplicative closure of $H=\{1,2,4,8\}$ extends confinement from $b$ to $(2b)^2$. But $-2b\equiv11$ is outside $H$, ruling out completion. In the reverse direction the delicate case is $d\mid b$ in class 11. Then $b/d\equiv 2\cdot11^{-1}\equiv7$, so $1$ and $2b/d$ are divisors of $nx$ with sum divisible by 15. No extra factor of 2 in $x$ is required. I independently confirmed $94441$ is prime, $x=2\cdot11807$, and offsets 3, 7, 11, 15 and 19 all fail there.

For a prime input, $p$ itself adds no forbidden factor. If $q\mid m$ lies outside $H$, then $k=m/q$ also lies outside $H$. The four unordered pairs listed in the note exhaust the products in classes 2 and 8. Multiplying each member of each pair by $1,2,4$ realizes every class in $-H$ among divisors of $x^2$. In particular $11$ supplies the Type I test and $-x$ supplies the Type II test. This agrees with the prime criterion in [Casafranca, §4](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L105-L112). The [Tne-max notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) lists 15 as an empirical candidate.

**An additional consequence.** Success at 15 for these primes is equivalent to divisors of $x^2$ occupying **every unit class modulo 15**. The positive classes 1, 2, 4 are automatic. Class 8 comes from $m$ if $m\equiv8$ and $4m$ if $m\equiv2$. Both divide $x^2=4m^2$. Conversely class 11 suffices. I checked this equivalence separately in Lean.

## Independent tests

I rebuilt the module with Lean 4.36.0 and imported the result from a temporary directory. The nine public theorems used only subsets of `propext`, `Classical.choice` and `Quot.sound`. I also checked that for a prime with `ThirdResidual` and failed `QuickII`, every positive successful offset is at least 19. The cutoff includes index 4 because the Mordell representatives below 192 are 1, 121 and 169, all nonprime.

For an independent enumeration I used SymPy's `primerange` and `factorint` without the project probe. For $N=nx$ I started from $R=\{1\}$ and for each $q^e\parallel N$ replaced $R$ by $\{r q^j\bmod t:r\in R,0\le j\le 2e\}$. At offset $t$ this tests whether $-N$ occurs among divisors of $N^2$ modulo $t$. For the prime branch tests I separately used $N=x$ and checked $11$ and $-x$ at 15.

| Sample | Success at 15 | Failure at 15 |
|---|---:|---:|
| Positive Mordell inputs below $10^6$, including composites | 4,423 | 2,722 |
| Mordell primes below $10^7$ | 8,357 | 12,156 |
| Same primes after failure at 3, 7 and 11 | 949 | 1,732 |

The general factor-pair test agreed with confinement throughout the first sample. The prime branch tests and the test for a prime factor outside $H$ agreed throughout the second. The third row reproduces the note's split using the general factor-pair test to determine the earlier failures.
