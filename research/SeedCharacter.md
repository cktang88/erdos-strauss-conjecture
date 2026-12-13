# Changing the orientation of a norm divisor

Lean checks the cases 5 and 6 in [NormOrientation](../ESC/NormOrientation.lean). The [review](reviews/SeedLean.md) explains why the new offset can even exceed the prime.

Paper proof, December 13. This extends the [small sign test](../ESC/SmallComplement.lean) by using an additional factor on the norm. It still needs a divisor in the base progression.

Let $p$ be a Mordell prime, $q>0$, $(q/p)=-1$, and $v=5$ or $6$ with $(q,v)=1$. Suppose
$$
N=p^2+4qv=st,\qquad 0<s<p,\qquad 4q\mid p+s.
$$
Suppose also that a prime $r\mid N$ satisfies
$$
r\equiv 1\pmod{4q},\qquad
r\equiv 9\pmod{20}\ (v=5)\quad\text{or}\quad r\equiv 5\pmod{24}\ (v=6).
$$
Then $p$ has a solution. For $r=4q+1$ the extra test is primality, $p^2\equiv v\pmod r$ and respectively $q\equiv2\pmod5$ or $q\equiv1\pmod6$.

Indeed [symbol](../ESC/SmallComplement.lean) gives $(v/s)=1$. Since $s\equiv3\pmod4$, at five this gives $s\equiv\pm1\equiv\pm p\pmod5$ as a set. At six it gives $s\equiv19,23\pmod{24}$ by quadratic reciprocity. The target in either case is $-p\bmod 4v$. If it fails, divide $s$ by $r$ when $r\mid s$, otherwise multiply it by $r$ since then $r\mid t$. This exchanges the two orientations while preserving the base class. Hence there is a divisor $u\equiv-p\pmod{4qv}$, using coprimality to combine the conditions. Its complement has the same class by $N\equiv p^2$ and $(p,4qv)=1$.

Put $a=\min(u,N/u)$. If $a\ge p$, then $a-p\ge2$ by parity and the class modulo four. Thus
$$
4qv\ge a^2-p^2=(a-p)(a+p)\ge 2(4qv),
$$
impossible. Now $K=(p+a)/4$ is divisible by $qv$ and [NormReroute.solution](../ESC/NormReroute.lean) applies. The initial divisor may fail the exact criterion, so this changes the offset.

| $p$ | $q$ | $v$ | $s$ | $r$ | $u$ | $a$ |
|---|---|---|---|---|---|---|
|30241|22|5|4431|89|394359|2319|
|171049|13|6|499|53|26447|26447|

Both examples have $r=4q+1$. Direct integer checks give $q^{(p-1)/2}\equiv-1\pmod p$ and $v\nmid q((p+s)/(4q))^2$. The auxiliary condition matters. For $p=1801,q=22,v=5$, the factorization $N=3^2\cdot19\cdot61\cdot311$ gives just $311$ short in the base class. It has the wrong sign modulo five. These are tests of one norm, with no global failure hypothesis.

## More than two orientations

For a fixed $v>1$ coprime to $pq$ with $(v/p)=1$, use
$$
H=\{x\in(\mathbb Z/4v)^\times:x\equiv1\bmod4,\ (v/x)=1\}.
$$
The symbol here is periodic modulo $4v$ on odd units. Suppose distinct primes $r_i\equiv1\bmod4q$ divide $N$ and their products with exponents between zero and $\operatorname{ord}_{r_i}N$ cover $H$ modulo $4v$. Each lies in $H$ since $p^2\equiv-4qv\bmod r_i$ and $(-q/r_i)=1$ by reciprocity. Strip **all** these primes from $s$ to obtain $b$. The quotient $(-p)/b$ modulo $4v$ lies in $H$ since $(v/(-p))=(v/p)$ as a periodic character and $(v/b)=1$. Multiplying $b$ by the indicated product therefore supplies $u$, with the entire exponent budget available. The preceding shortness argument applies unchanged. For $v=7$ one prime $r\equiv2,4\bmod7$ with $r^2\mid N$ and $r\equiv1\bmod4q$ suffices. The coverage assumption is stronger than group generation.

The next test is to obtain both the auxiliary factor and a base divisor from **one** construction. The auxiliary prime alone is in class 1 modulo $4q$, so its powers cannot supply the base divisor.

## Source check

The live GitHub searches for [quadratic character Lean projects](https://github.com/DINGCHUAN-ZHENG/lean-quadratic-characters), [AI proof work](https://github.com/RakTikoo/erdos-straus-certified-results), [Erdős–Straus Lean](https://github.com/Adeel-19U/erdos-straus-lean) and [notebooks](https://github.com/Tne-max/erdos-straus-solver) supplied no verified replacement for the joint hypothesis. The focused arXiv and OpenAlex queries were rate limited. The earlier same-session arXiv search returned [the adjacent exceptional-set paper](https://arxiv.org/abs/2611.14167v2). No external theorem is assumed.
