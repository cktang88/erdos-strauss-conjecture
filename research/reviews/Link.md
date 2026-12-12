# Independent review of the common-offset test

**Verdict, December 12, 2026 UTC.** I found no gap in [the proofs](../../ESC/Link.lean), [note](../Link.md) or [script](../../scripts/link.py), with SHA-256 prefixes `6a60e94890f1`, `68eb365381d1` and `7daa8a5265f7`. I rebuilt the file using Lean 4.36 and imported the eight public theorems. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The count of offsets and the additional checks below are on paper or computational.

## Which opposite pairs occur?

The label equations imply
$$
4dD(a+kA)+kd+D=s(Dt+kdT).
$$
Both $4d$ and $4D$ are coprime to $s$ since $st=4da+1$ and $sT=4DA+1$. Thus the two divisibility tests are equivalent. The implication from the labels to a solution uses $4d,4D\mid p+s$ and $k\mid p$. For $s<p$ the reverse exclusion of $-a/p$ uses the two indices in the opposite order and $p$ invertible modulo $s$.

**Scope of the short links.** Let $0<s<p$, $s\equiv3\pmod4$, $x=(p+s)/4$. Every $d\mid x$ has $\gcd(s,4d)=1$. Taking $t$ to be the least positive inverse of $s$ modulo $4d$ gives $t\equiv3\pmod4$, $4d\mid pt+1$, and an edge with $a=(st-1)/(4d)$. Adding multiples of $4d$ allows a choice distinct from any one other index. If one allows arbitrary labels and unbounded indices, joining edges recovers exactly the usual opposite-divisor test on $px$. Indeed $p\nmid x$, so a pair of divisors of $px$ reduces to $kd,D$ with $d,D\mid x$, $k=1,p$, after removing a common $p$ and interchanging members as necessary.

Requiring both offsets to be the short representatives adds $s<4\min(d,D)$. With unbounded indices this is equivalent to finding
$$
\gcd(u,v)=1,\quad uv\mid x,\quad s\mid ku+v,
\qquad \max(u,v)<4x/s.
$$
Write $d=gu,D=gv$ and cancel $g$, which is coprime to $s$. The largest possible common factor for a given reduced pair is $g=x/(uv)$. At this scale the displayed bound is exactly the shortness condition. No bound on $t,T$ or failure of their initial windows follows from this converse.

For example, at $p=1009,s=95,x=276$, enumerating $d,D\mid276$ gives only $(k,d,D)=(1,3,92),(1,92,3)$ with $s\mid kd+D$. Both yield completions but neither is short. This shows the effect of the restriction at one offset.

## Counting and separation

In a group of divisors with common $(s,t)$ put $G=\operatorname{lcm}(d)$ and $b=(st-1)/(4G)$. Then $b$ is exactly the gcd of the group's labels $a=(G/d)b$, since $\gcd_d(G/d)=1$. A unit-family failure forces $b\ge2$. Thus two prime labels in a group must coincide and determine the same divisor. Also $2G\le(st-1)/4<dt$ for each member.

Under failure of the window at $t$, the proof of the count uses a different argument. One has $G\mid K_t$ and $4G\mid p+s$, so $K_t/G+b=tX_s/G$. Thus $b\mid K_t$ would supply opposite divisors. With $m$ the least positive nondivisor of $K_t$ this forces $m\le b<t$. Distinct divisors in a group give distinct labels below $t$ divisible by $b$, proving the stated bound for any subset. I checked this on all 1,745 failed windows at primes $p<1000$ with $p\equiv1\pmod4$, $3\le t<\min(120,p)$ and $t\equiv3\pmod4$, across 11,385 offset groups.

## Examples and limitations

I ran the script and independently generated edges using $s=t^{-1}\bmod 4d$. I checked both starting failures by testing for $r\mid B^2$, $r\equiv-B\pmod t$, at $B=K_t$ and $B=p(p+t)/4$. I checked the dual row by multiplying two divisors of $(t+1)/4$. Each starting index misses all three tests. The full lists of $(d,a)$ at the indicated targets are

| $p$ | $s$ | First index and pairs | Second index and pairs |
|---:|---:|---|---|
| 944329 | 47 | $603\to(109,65)$ | $55\to(19,34),(38,17)$ |
| 171292489 | 35 | $3\to(13,2)$ | $215\to(19,99),(57,33)$ |

No internal pairing succeeds. For the two successful joins I checked the equations directly with exact fractions at $(236094,4743626640,25698437786546160)$ and $(42823131,1128504722425086,257378270026774)$. The second gives $r=9766679,h=1502566$. At $944329$ the control windows $155,179$ give respectively 12 and 30 distinct offsets from 16 and 32 divisors, with no label 1.

**A whole supply can miss.** At $2521$ the four divisors of $K_3=1891$ give offsets $3,83,163,5043$ with $X_s=631,651,671,1891$. In each case $\gcd(s,pX_s)=1$. The full square-divisor lists for $(pX_s)^2$ have lengths $9,81,27,27$ respectively. None contains the required residue $-pX_s$, so any choice of the second index fails at each of these offsets. This includes $5043>p$. Failure of the full unit family is not a premise of this example.

I checked [Elsholtz–Tao, Remark 2.5](https://arxiv.org/html/1107.1010v6#S2.SS5.1), [Bello-Hernández, Benito and Fernández, Remark 4.1](https://arxiv.org/html/1010.2035v2), [Pasky's inverse notes](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md) and [Hughes's fixed-shift test](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean#L401-L438). The distinction here is which edges are short and how different starting indices can share an offset. No universal hit follows from these checks.
