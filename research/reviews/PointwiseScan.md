# Review of transfers and the independent model

**December 12, 2026 UTC.** I reviewed [the paper argument](../PointwiseScan.md) and [the Lean file](../../ESC/PointwiseScan.lean) at SHA-256 prefixes `ffb1c5e199b4` and `686446ebefc7`. **No gap found.** Lean checked `scalar_order` and `transfer_power` with only `propext`, `Classical.choice` and `Quot.sound`. These two identities apply to a finite set in any field. The prime counts, amplification bounds and probability calculation are on paper.

## Uniformity and counting

The transfer hypothesis at a prime $q$ must hold for **every** unit outside the forbidden set. Restricting it to the particular candidate $p$ loses the conclusions. The use of $x\equiv1\pmod4$ is consistent with quantifying over all units modulo odd $q$ by CRT. For $I_q$ the same congruence modulo 4 gives $4q\mid x+s$, so the elementary construction in [Inverse](../../ESC/Inverse.lean) works even without a search bound on $q$. For $D_q$ see [dual to fixed](../../ESC/Transfer.lean). Both residue sets are units. Their inverses use $16i^2\equiv1$ and $se\equiv1\pmod{4q}$, respectively. The three target points are distinct because $q\ge7$ excludes the prime factors of $4-1$ and $16-1$.

The total divisor estimate can be taken over integers before restricting to primes. For $i$ the local inequality is $2b+1\le(b+1)(b+2)/2$ at exponent $b$. For $4q^2+1$ each odd prime dividing a modulus gives at most two roots and the derivative $8q$ is a unit at each root. There are no roots modulo an even integer. Doubling the contribution from $d\le4H+1$ covers all divisors. The sums of $\tau(d)$ and $\tau(d)/d$ up to this limit are $O(H\log H)$ and $O(\log^2 H)$. Thus the discarded count is $O(H/\log^2 H)=o(|\mathcal Q|)$.

For scalings the image of the forbidden set contains the set itself, and equal cardinalities force equality. The product cancels because the set omits zero. Inversion reduces to the same calculation. For $p,n\ge2$ and $n\ne p$ every integer factor in the large product is nonzero. The logarithmic upper bound is $O((\log N)^3)$ versus the required $\gg_\delta H$. In the inversion-only case the factors involving $np$ remain nonzero even on the diagonal.

For fractional linear maps the extra preimages $0,\infty$ are essential. The hypothesis restricts neither of them, and including both gives the claimed upper bound. Each output may choose its own successful primes. After discarding the large rows and sampling fewer than $k$ primes the remaining successful fraction for that output is still at least $\delta/2$ for large $N$. CRT gives uniqueness in $[2,N]$ even at product exactly $N$. The resulting logarithmic count $O_\delta((\log N)^{3/4}\log\log N)$ is $o(\log N)$. The argument leaves open transformations justified by combining several failures.

## Independent events and the actual sieves

I compared [Trybushnyi v2, Proposition 9.1 and Remark 9.2](https://arxiv.org/abs/2611.14167v2) and [Elsholtz–Tao v6, (8.2) and (9.3)](https://arxiv.org/abs/1107.1010v6). The former proves the independent Type II bound and discusses the extension. Here the inverse labels use $\varphi(4ad)\ge\varphi(ad)$ and at most $O(\log(2X))$ dyadic blocks in (8.2). In (9.3) the range is $m\ll N^{4/5}$, so taking $N$ of order $X^{5/4}$ gives the required estimate, with $\tau(i^2)\le\tau_3(i)\le\tau_3(4i)$. A duplicate residue counted under different labels only enlarges these upper bounds.

Writing $W(X)=\sum_{m\le X}w$ over labels gives
$$
\sum w m^{-\sigma}=\sigma\int_1^\infty W(x)x^{-1-\sigma}\,dx
\ll\sigma\int_0^\infty(1+y)^3 e^{-\sigma y}\,dy\ll\sigma^{-3}
$$
for $0<\sigma\le1$. Also $w/(1-w)\le2w$. The all-zero evaluation is taken on the finite support with $m\le\xi$. It does not require a positive probability of avoiding infinitely many events. The downward-closed support gives the orthonormal change of basis, so the stated lower bound for the second moment follows. Independence and the **product** cutoff both matter. Actual labels can be incompatible or coincide.

### Further check after the Mordell filters

The same model bound holds if the uniform-unit marginals are first conditioned on any one of the six fixed Mordell classes modulo 840, then made independent. Remove incompatible labels. For $h=\gcd(m,840)$ a compatible label has weight $\varphi(h)/\varphi(m)$ by CRT. This is at most $\varphi(840)/\varphi(m)$, preserving the total weight estimate up to a constant. If $m\nmid840$ then $\varphi(m)/\varphi(h)\ge2$ by prime powers, since $840$ is even.

If $m\mid840$ no compatible label exists. Each Mordell class is a unit square modulo 840. In the dual row $m=4i-1$, any divisor of $i$ has Jacobi symbol $+1$ at $m$ by [the negative-one lemma](../../ESC/SieveDepth.lean). Splitting $b\mid i^2$ into two such divisors shows $-4b$ has symbol $-1$. In the inverse row $m=4ad$, let $z^2$ represent the class. Compatibility would give $4d\mid z^2+s$ with $s\equiv3\pmod4$ and $s\mid4a^2d+1$. Then $J(d,s)=-1$ while $J(d,z^2)=1$, contradicting [`sign_flip_modulus`](../../ESC/Remaining.lean). I also enumerated all divisors of 840 and checked the 60 inverse and 14 dual labels directly against all six classes. This extension concerns only the model, with no assertion of independence in a fixed progression.

## Source check

I confirmed the current arXiv revisions and the five listed GitHub heads, and found [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952) closed with five comments. [Dahan v1](https://arxiv.org/abs/2611.08717v1) gives the full exponent $(\log N)^{5/7}/(\log\log N)^{2/7}$, with the stronger result restricted to structured components. Trybushnyi's full result takes $4\le K\le(\log N)^3/B$, hence applies at $K=4$ for large $N$. Both upper bounds grow without bound at that fixed $K$. Neither excludes an isolated exception. This review checks the cited statements and their application here, without re-proving the two external sieve theorems.
