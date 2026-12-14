# Start with a small prime, lift a root, and transfer one factor

Paper construction. The determinant $qd-b^2=pL$ in [the mixed-sign test](MixedFrame.md) makes the following supply of starting points unconditional. The sign test at the end is still open.

Let $p$ be a Mordell prime, so $p\equiv1\bmod24$. For $1\le L<p$ put $B=\lfloor\sqrt{4pL/3}\rfloor$. A seed consists of a prime $\ell\le B$ with $(\ell/p)=-1$ and $c^2\equiv-pL\bmod\ell$. Zero roots are allowed.

## There is a seed for every L

[PrimeSeed.supply](../ESC/PrimeSeed.lean) proves the assertion even for primes $p\equiv1\bmod4$, using a descent on primes directly. Here is a geometric derivation.

If a prime factor of $L$ has negative character it works, since $L\le B$. Otherwise choose by CRT and Dirichlet a prime $Q\equiv-1\bmod4L$ with $(Q/p)=-1$. Then $(-L/Q)=-1$ by reciprocity. Each odd prime dividing $L$ is a square modulo $Q$, and if $L$ is even then $Q\equiv7\bmod8$. Thus $(-pL/Q)=1$. Choose a square root $b$ and put $D=(pL+b^2)/Q$.

The integral matrix with rows $(Q,b),(b,D)$ is positive definite of determinant $pL$. Its quadratic form modulo $p$ is $Q(x+bQ^{-1}y)^2$, so every represented value prime to $p$ has negative character. By integral shears and swaps of the basis put it in the form with rows $(U,z),(z,V)$ where $2|z|\le U\le V$. Indeed center the off-diagonal entry modulo the first diagonal and swap if the second diagonal is smaller. Each swap strictly decreases the first. Now $3U^2\le4pL$ and $U<2p$. If $U=p$, then $p\mid z$ by the determinant condition so $z=0$ by centering, forcing $V=L<p$ in contradiction with $U\le V$. Thus $p\nmid U$. Some prime $\ell\mid U$ is negative, and $\ell\mid pL+z^2$.

## A sufficient and necessary search after QuickII fails

Choose a seed. Lift $c$ to $b$ with $0<b<p$ and $b\equiv\pm c\bmod\ell$. This is a basis shear, allowing a sign reversal. Transfer a factor $F$ of $(pL+b^2)/\ell$ to $\ell$, giving
$$
 d=\ell F\le B,\qquad q=(pL+b^2)/d.
$$
Keep $q\equiv-1\bmod4L$, take $aA=(q+1)/(4L)$ and set $s=(d+b^2)/L$, automatically integral. The last test is $s\mid4a^2d+1$. A hit gives the [mixed construction](MixedFrame.md).

Conversely suppose a solution exists under full QuickII failure. [TightI](Remaining.md) supplies $s<p$, $p+s=4Aad$, $s\mid4a^2d+1$ and $(d/p)=-1$. Here $Aa\ge2$, since otherwise $s\mid p+1$ with $4\mid s+1$, giving a linear Type II witness. In particular $d<p/4$. Choose $1\le c_0\le(s-1)/2$ with $2ac_0\equiv\pm1\bmod s$. Set
$$
 k=\max(1,\lfloor\sqrt{p/(2s)}\rfloor),\qquad b=ks-c_0,\qquad L=(d+b^2)/s.
$$
Then $L$ is a positive integer and $b<p$. For $s\le p/2$, $b^2\le ps/2$ and $b>(k-1/2)s>\sqrt{ps/32}$ since $p<2(k+1)^2s$. Hence $L<p/2+p/12$ and $3d^2<3(3p/16)^2<4pL$. For $s>p/2$ we have $b>s/2$ and $s/4<L<s+d/s<p$. This also gives $3d^2<4pL$. Thus one negative prime factor of $d$ supplies the required seed and the single transfer works with $F=d/\ell$. No assumption about computing a solution from a chosen seed was used.

## Why both operations matter

At $225289$ the [unique hit](MixedFrame.md) for $L\le3$ has $L=3$. Start at $\ell=41$, $c=10$. Lift to $31$ and transfer 4 from 16508 to 41. The result has $(d,b,q)=(164,31,4127)$, with $a=2,A=172$. No sequence of unimodular basis changes alone can do this from **any** of the bounded prime seeds. The resulting form represents no prime up to $B=949$. With second coordinate zero it gives $164x^2$, otherwise completing the square gives a value at least $3p/164>949$.

At $132721$, using only reduced forms for $L=1,2,3$ fails. But $\ell=11$, $L=1$, $c=4$ and $b=18$ give $(d,q)=(11,12095)$ with $F=1$, $a=54,A=56$. This misses the reduced interval $2|b|\le d$. The reduced-form experiment checks **both** assignments of $d,q$ to the two diagonals $U,V$ independently of the restriction $d\le B$ in the preceding equivalence. A hit requires $(d/p)=-1$ by [typeI_sign](../ESC/Remaining.lean). If $d=V$, the other diagonal also has negative character since $UV\equiv b^2\bmod p$ and $U<p$ on these inputs. So enumerating $U$ from negative seeds captures all possible reduced hits. In the printed examples at 1201, 3361 and 18481, $d$ is respectively 62, 173 and 214, larger than $B=56,94,156$. They illustrate the reduced-form test only.

The [replay](../scripts/form_exchange.py) uses only $p$ to generate the reduced candidates from seeds, checks the failure and recovers eight other controls.

## Source check

December 13 Chicago. [Elsholtz and Tao](https://arxiv.org/abs/1107.1010), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), the [December 12 exceptional-set preprint](https://doi.org/10.5281/zenodo.25137343), [inverse divisor-sum abstract](https://doi.org/10.5281/zenodo.24885065), [Potter and Foxworth](https://github.com/pottertech/erdos-straus-divisor-residue/tree/49192c51c072ccb1b2765373a56bd2ccf4b9377c), [Pasky](https://github.com/pasky/erdos-straus/tree/89752005d0c30e3515dbe4e49887d30711f3cc20), [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), [Lean builds](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [AI catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9) and [solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) were checked via searches, metadata or project summaries. No external claim about Egyptian fractions enters the argument. Problem 242 returned 403.
