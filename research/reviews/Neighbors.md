# Independent check of the neighboring multiples

December 12, 2026 UTC. Reviewed [Lean](../../ESC/Neighbors.lean) and [note](../Neighbors.md), SHA-256 prefixes `472f9bedc770` and `0ad154e1016b`. A fresh Lean run with `#print axioms` on all ten declarations reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

**The stated implications hold.** Before cancellation the two forms are $4j(p-k)$ and $4j(p+k+1)$. Half their difference yields $p+u=2js$ with $s=2k+1$. For $k>0$ we have $0<u<p$ and $\gcd(u,s)=1$ by primality. Thus $u\mid s+p$ iff $u\mid 2j+1$, while $4\mid s+p$ iff $k$ is odd. Oddness of $u$ lets the two tests combine. The other branch $4u\mid s+1$ needs no primality. The obstruction in `blocked` is specific to this latter branch under $3\mid M$ and failure of `QuickII M`.

In `recover`, $v+1$ is an odd multiple of $u$. The candidate $v+1=u$ would imply $4\mid s-1$ despite $s\equiv3\pmod4$. With $u>1$ this forces $v>u+1$. The order $v<s$ is needed for $j\le k$. The inverse therefore covers a restricted slice of the $a=1$ line. Uniqueness counts distinct full cofactors under the square-root cutoff. It does not establish distinct unordered solutions.

## Reproduction

I recomputed all nine table rows using reduced fractions $(4jC-ap)/a$ for $(C,a)=(p-k,4j-1),(p+k+1,4j+1)$, and evaluated both divisibility conditions directly with $u=2js-p$. Every entry matched. At $944329$ all 240 eligible indices miss. For $2494340809$ and $j=98$ I verified $491\mid s$, $300\mid p+491$, $300\nmid p+s$ and by trial division that no divisor of $p+75$ is $-1$ modulo 300. At each of the five Lean examples I also checked $4xyz=p(xy+xz+yz)$ directly for $d=(s+1)/(4u)$, $(x,y,z)=(2jdu,2jdp,pdu)$.

I reused [blind.cpp](../../scripts/blind.cpp) (SHA-256 prefix `b679af46f3e2`) for the selection and exact-divisor tests on $[2,8\cdot10^9)$. My replacement for the two remainder calls skipped $j\mid M$, formed $s=2\lfloor M/j\rfloor+1$, required $2js>p$ and checked $4(2js-p)$ dividing $s+p$ or $s+1$. All 969 distinct selected misses passed, split 682 and 287 at $5\cdot10^9$. In Python I trial-divided each surviving input to check primality and rechecked each first successful index and every preceding index by the simplified tests. The maximum was $j=7542$ at $p=3648863689$, with $s=241903$ and $u=1163$. This independently checks the new rule on the shared selection. Completeness of that selection depends on the original prefilter.

The refreshed [Dahan paper](https://arxiv.org/abs/2608.24035v2), [Dahan repository](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/tree/4f95205fcdc13e2dfe03601e460ffb5ef816584e) and [Pasky memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md) give context for the divisor conditions and joint factorization. The finite checks leave the existence of a hit for every residual input open.
