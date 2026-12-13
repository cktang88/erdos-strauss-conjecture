# Independent review of SharedLabel

**Pass, with a stronger sufficient condition.** Rerunning the [Lean source](../../ESC/SharedLabel.lean) at SHA-256 prefix b2cdc2fd7e79 with axiom queries for all fourteen theorems gave only propext, Classical.choice and Quot.sound. The [note](../SharedLabel.md) correctly separates the paper argument from the checked modular identity.

## Arithmetic and signs

In the reciprocal row $4d\mid pt+1$ gives $J(d,p)J(d,t)=1$. The short row uses odd $p,t$, $4d\mid p+t$ and $0<t<p$, so $p\nmid K$. Both permit even divisors. For a link all four factors are units at $p$, so $e=\pm1$. The negative orientation solves immediately. With positive orientation the transfer gives $s_x e J(v,p)=s_y J(v,p)$, hence $s_y=e s_x$. Consequently $DA=BD$ for the stated indexing. Nonvanishing of the diagonal is explicit in det_force. The cellwise bit identity counts weights equal to $-1$ before reducing modulo two.

At $2636929$ I obtained the three residue pairs $(101,2),(38,38),(1,1)$ and signs $J(u,p)=-1,J(v,p)=1$ throughout by Euler's criterion. The first row also has $719\cdot2\mid K$. The triangle permutation has determinant $+1$ and its negative has determinant $-1$. A dual hit exists at $i=5,r=25$. The earlier [coset report](../Cosets.md) concerns only retained rows.

## The two-error argument and a factor of two

I checked the [planar theorem and corollary](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L174-L304). The quoted hypotheses suffice. The three summands are restrictions of the same integral lift, so the factor of three in the note is valid. One can replace it by **two** under exactly the same assumptions. This strengthening is on paper and uses the stated preprint theorem.

Write $C=\sum_j2^{w_j/\Delta}$ with $\Delta=3/2$. For each compatible complex system let $\varphi$ be its pre-logarithmic spectral functional at the three sites. Summation is a restriction of direct sum using the fold map at every site, hence $\varphi(\widetilde U)\le C$. Let $D_i$ be the three diagonal sign-bit matrices and $A_i$ the integer output maps. Form
$$
P(t)=\left(\bigotimes_{i=1}^3 A_i(I+tD_i)\right)\widetilde U,\qquad
W(t)=\frac{P(t)-P(0)}t .
$$
The polynomial $W$ has degree at most two. Under failure, $W(0)=[t]P(t)=Z$ is the integral tensor in the note with $Z\equiv Y\bmod2$. For every nonzero complex $t$, $\varphi(W(t))\le2C$ by two restrictions, absorbing scalar coefficients into a single leg of each. Interpolation of $W(t)^{\otimes n}$ at $2n+1$ distinct nonzero scalars expresses $Z^{\otimes n}$ as a complex linear combination of those powers. Thus uniformly
$$
\varphi(Z^{\otimes n})\le(2n+1)(2C)^n .
$$
No continuity of spectral functionals is needed. Only the **exact** $Z^{\otimes n}$ enters the arithmetic theorem. Its difference from $Y^{\otimes n}$ is even entrywise, so $b=0,q=1,L=0$ and $\alpha=\beta=0$. Assuming a nonempty wire sum, taking the supremum gives
$$
nw(Y)\le\Delta\log_2\!\big((2n+1)(2C)^n\big)+\Delta\log_2 3 .
$$
An empty wire sum would already contradict the nonzero reduction of $Y$. Dividing by $n$ shows that $2^{w(Y)/\Delta}>2C$ suffices. The complex interpolation does not divide an integer restriction modulo two.

## Progressions and controls

For $t=4095$ the exact period is $\operatorname{lcm}(840,2^{21}\cdot2047)=450751365120$ since $t$ is coprime to $2^{21}\cdot2047$. The stated residue $450734592001$ is coprime to the period and satisfies both required congruences. Adding nine periods gives the stated prime, independently verified by trial division through the square root. I checked all 64 cells. The exponent lies in $[3,19]$, and the only negative cells have $i=j=k$, each with $(d,v)=(2048,2047)$. Indeed $J(2,4095)=1$ and $J(-1,4095)=-1$. The all-ones lift is a restriction of a dimension-one wire product and costs zero bits. The diagonal of size four costs $\Delta\log_2 4$.

**A test separating the two thresholds.** Take $t=255$, $I=\{0,1,3\}$, exponents $i,j,7-2k$ and primes
$$
p\equiv312049921\bmod436961280 .
$$
This reduced progression has $p\equiv1\bmod840$ and $2^{13}\cdot127\mid K=(255p+1)/4$. The exponent lies in $[1,13]$. Reducing the exponent to its residue $s$ modulo 8 gives the least signed representative $2^s$ for $s<7$ and $127$ for $s=7$. Again $J(2,255)=1$ and $J(-1,255)=-1$. Since $|i+j-2k|\le6$ and the set contains no nonconstant three-term arithmetic progression, the negative counts form a diagonal of size three. I trial-divided $p=1185972481$ and verified all 27 cells by Euler's criterion. With $C=1$ the original strict inequality fails at equality, while $3>2$ passes the stronger one. This is still an example with an immediate opposite pair $127+128=255$. The new threshold does not establish existence of a qualifying array at a general prime.
