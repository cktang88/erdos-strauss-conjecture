# Review of the shifted negative coefficient

**Pass.** I recompiled [NormDescent.lean](../../ESC/NormDescent.lean) at SHA-256 prefix `98a85b1cfa3a`. The public theorem `supply` and the private lemma `shift` reported only `propext`, `Classical.choice`, and `Quot.sound`. The [note](../NormDescent.md) correctly distinguishes the Lean implication from the existence of the representations. The extra observations here are on paper.

## Sign and size

For a Mordell prime, $p\equiv1\bmod8$ and $(x,y)=1$ in $p=x^2+2y^2$. Thus $x$ is odd and $\chi(x)=(p/x)=(2/x)$, also for composite $x$. The ring $\mathbb Z[\sqrt{-2}]$ is norm Euclidean by rounding both real coordinates, at cost at most $1/4+2/4<1$. This justifies the use of splitting and norm multiplicativity.

For $E=xt+ys$, direct expansion gives
$$
p(p+2b^2)-18E^2=9(xs-2yt)^2.
$$
Since $2b^2<p/8$, the strict bound $4E<p$ follows. At least one of $s,t$ is positive, and $x,y$ are positive. Every odd prime dividing $3t+b$ is less than $p$ and sees $p$ as a nonzero square. Hence the entire factor has positive character, including its power of two. The square congruence in the note has nonzero left side modulo $p$, so it fixes the sign of $E$. This sign calculation requires the negative character of $x$ as a hypothesis.

## Checking the shifted factorizations

The choices $b=2,4,1$ give $2b^2\equiv8,5,2\bmod9$, as required. For the first and last choices a prime factor in class 5 modulo 8 can indeed be multiplied by 3 using the reserved factor 9. The tests are [GlobalII](../GlobalII.md) with $(d,i)=(2,1)$ and [Type II](../TypeII.md) with $(u,a)=(2,1)$ respectively.

For $b=4$, $n\equiv1,9\bmod16$. Applying the test for $(d,i)=(2,2)$ to divisors of $n$ multiplied by $1,3,9$ excludes $15,5,7$ modulo 16. The other odd residues are $H$ and 13. The count of 13 must be even by the quotient group of order two. Three copies give 5, and $13\{3,9,11\}=\{7,5,15\}$ modulo 16. Hence two copies force all other factors to be 1. The distinction between one squared inert prime and two distinct inert primes is necessary.

**The exception still supplies a small negative coefficient.** For any prime $r\equiv13\bmod16$ dividing $n$ in this case,
$$
4r\le4n=4(p+32)/9<p,\qquad
\chi(r)=(p/r)=(-32/r)=(-2/r)=-1.
$$
Here $p>256$ suffices. Thus the exceptional branch can use $d=r$ without a second norm representation. The [divisor condition](../NormDivisor.md) remains open.

## Independent finite checks

I verified primality of 225289 and 25033 by trial division and recovered $E=51534$, $|xt-ys|=43734$. I scanned **all** integers $0<4d<p$ and divided out $2,3,7,37,197,409,467$, exactly the support in the note. Euler's criterion left 124 negative coefficients. For each of the 1804 pairs $(d,u)$ I set $m=4du$, $N=p^2+mu$ and enumerated positive $z\equiv-p\bmod m$ through $\lfloor\sqrt N\rfloor$. This is exhaustive because $N\equiv p^2\bmod m$ and $(p,m)=1$, so a successful divisor has a successful complement. All 8207 tested remainders were nonzero. The Type II hit follows separately from $225289+128=2591\cdot87$ and $32\mid2592$.

Adding the prime factors of $t$ changes this example. At $225289$, $17\mid102$ has negative character and $(d,u,z)=(17,83,471)$ works, since $N=471\cdot107761363$ and $p+471=40\cdot5644$. **Negative prime factors of $t$ alone can also miss.** At the other [square-class failure](SplitPrime.md) $p=291481=373^2+2\cdot276^2$, $b=1$ gives $n=32387$. Testing $0\le t\le127$ yields exactly $(s,t)=(177,23),(153,67)$. The characters of 23 and 67 are $+1$ and $-1$, respectively. For $d=67$ the same enumeration over 1087 indices and 8196 candidate divisors gave zero hits. Both primes have Type II hits, so these checks leave open an argument using the full Type II exclusions.

I also checked the three linked arXiv abstracts and four GitHub commit records. Their scope matches the source paragraph. No external formal result is needed to replay the local implication.
