# Referee report on the two right lifts

**Pass.** I replayed [FareyPath.lean](../../ESC/FareyPath.lean) at SHA-256 prefix `1dd936e104ea` and checked the [argument](../FareyPath.md) at `5f6725839ad4`. All four public theorems `quick`, `exact`, `lifts` and `inside` report only `propext`, `Classical.choice` and `Quot.sound`. The family and refinements below are on paper.

## Quantifiers and arithmetic

Ordering the two positive factors supplied by `Negative.of_quick` gives $t\le b$ and $0<R\le b+t\le2b$. Even if $b\mid p$, the two possible positive $R$ are exactly $b-r_b$ and $2b-r_b$. An unrestricted witness in the other direction yields $Ru=b+t$ and
$$
(Bu-1)b=pu+t,\qquad 4tu\mid Bu.
$$
Here $B$ is positive and divisible by $4t$, so there is no issue with subtracting 1. The reverse implication uses only $p=4M+1$ prime and $3\mid M$. At the second lift the ordered bound forces $u=1$. For $aR-bL=c$, multiplication by $R$ gives $R(a-Lu)=c-Lt$, proving the strict interior test including the boundary case $Lt=c$.

The CRT conditions are compatible because $q$ divides neither $z$ nor the prescribed small-prime modulus. Since $p\equiv1\bmod8$, reciprocity puts the first prime nonresidue at $q$, which suffices by multiplicativity. The identity $N(pa+c)=p^2+pz+jz-1$ proves $b$ integral because $p\equiv1\bmod z$ and $\gcd(N,z)=1$. One has $2q<c<z$, $a>z^2$ and $b>pa/z>pc$. Thus $0<b-pa/z<1$, and every intermediate rational $h/m$ has $m>b/c$ by the determinant bound. At $a$, the condition $z\mid a+t$ would imply $z\mid1+Nt$ even for the largest allowed $t=2q$, which the strict size bound excludes. For initial indices $2\le m\le K$, the quotient is $(p-1)/m$ divisible by 4, while $F_1=p\equiv1\bmod4$. Both lifts fail at each such index.

Independently I used $q=11,z=1951,w=7,\ell=19$ and found $p=7984428481$ (prime by trial division through 89355). This gives $j=47,c=1042,a=90732164,b=371319566573226$. I checked all $t$ dividing $B/4$ when integral at both lifts of both endpoints and indices 1 through 10. Every such test fails, while $19\mid p+1$ supplies QuickII elsewhere.

## Two stronger controls

**No intervening left sample even without quotient buckets.** An intermediate index $m$ must exceed $b/c>p$. Its left coordinate satisfies
$$
p/m<pc/b<zc/a<c/z<1-1/N<1-z/a.
$$
The last inequalities follow from $j<N$ and $a>z^2$, $z>N$. This puts the left coordinate below the entire gap. The monotonicity argument in the note already handles all right coordinates.

**One can demand an arbitrarily large prime determinant and coprime indices.** Fix $q,w,N$ as there. First fix $1\le j<N$ by $j\equiv7\bmod8$, $j\equiv-w^{-1}\bmod q$. Let $U$ be the product of all odd primes below $q$. Choose $z_0$ with
$$
jz_0\equiv1+N\pmod{N^2},\qquad z_0\equiv0\pmod U.
$$
Then $z=z_0+N^2 U h$ has the required residues for all $h$, and $c=c_0+jNUh$ with $c_0=(jz_0-1)/N$. We have $c_0\equiv1\bmod N$ and $jz_0-Nc_0=1$, so $c_0$ is coprime to $jNU$. Dirichlet gives arbitrarily large primes $c$ in this progression. Each is coprime to $z$, $N$ and the fixed small-prime modulus. Impose the extra condition $p\equiv z\bmod c$ before choosing a fresh $\ell$. Then $Na\equiv2z\not\equiv0\bmod c$, and $\gcd(a,b)\mid bz-pa=c$ implies $\gcd(a,b)=1$. More generally one may select either quadratic sign for $p$ at $c$ by choosing any unit of that sign other than $-z$ modulo $c$. This does not affect leastness of $q$.

These refinements exclude explanations based on nonprimitive pairs, small factors of the determinant or a hidden intervening fraction from another bucket. They do not exclude QuickII elsewhere or force a successful remainder pair at a hypothetical global QuickII failure.
