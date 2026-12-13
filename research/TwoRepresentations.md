# Two primitive representations still obstruct rational quotient rules

**Paper deduction.** In each class 289 and 529 modulo 840, for any fixed finite list of rational functions assigning $(t,x,y)$ from $p$ and **two arbitrary primitive representations** of $p+14$ by either form $x^2+14y^2$ or $2x^2+7y^2$ in [ReservePrime](ReservePrime.md), there are $\gg X/(\log X)^{3/2}$ primes up to $X$ where both forms occur and every assignment misses. The count allows trying all representation pairs, including independent choices. Here $v_3(p+14)=3$. Success requires only
$$
t,x,y>0\text{ integral},\quad 4K=p+t,\quad K\in\mathbb Z,\quad p\nmid K,\quad
x,y\mid K,\quad t\mid x+py .
$$
Hence the result covers [the negative quotient](NegativeOffset.md) even with its two divisor signs omitted. This does not impose complete Type II failure. A gcd algorithm used after the two representations, unboundedly many formulas or independent representations of different shifts are outside the claim.

## Two factors and one variable ratio

By the fixed conversion at valuation three, absorb finitely many sign and linear maps into the list and take both representations as primitive $\alpha,\beta\in\mathbb Z[\tau]$ of norm $p+14$, $\tau^2=-14$. Write
$$
28\alpha=(r+s\tau)(U+V\tau),\qquad
28\beta=(r-s\tau)(U+V\tau).
$$
Indeed $\alpha/\beta=z/\bar z$ with $z=\alpha+\beta$ unless this vanishes, when take $z=\tau$. Clear denominators and normalize $z=r+s\tau$ to coprime integer coordinates. For $\delta=\alpha/z=\beta/\bar z$ both $2r\delta$ and $2s\tau\delta$ are integral in the order, hence so is $28\delta$ by Bézout. Each pair has content dividing 28 by primitivity of $\alpha$. Swapping the factors conjugates $\beta$, an allowed change. Assume the first pair has smaller maximum norm of the coordinates. In a dyadic block $T\le\max(|r|,|s|)<2T$ we have
$$
T\ll X^{1/4},\qquad |U|,|V|\ll \sqrt X/T,\qquad
h=r^2+14s^2\mid 28^2(p+14).
$$

Take the chart $s\ne0$, put $\theta=r/s$, and use $sU,sV$ as the large variables. Then p is the polynomial
$$P=(\theta^2+14)((sU)^2+14(sV)^2)/28^2-14.$$
The inputs and rational outputs are functions over $\mathbb Q(\theta)$ of the large variables. Any finitely many fixed ratios, including infinity, give finitely many fixed $(r,s)$ since their content divides 28. They can be treated separately by the fixed-pair argument below.

Adjoin the rational outputs $K,z=K/x,w=K/y,B_1=(x+Py)/t,B_2=(w+Pz)/t$. All are integral at success because $(t,K)=1$ and $xy(w+Pz)=K(x+Py)$. If any output is generically nonpolynomial in the large variables, the [Bézout argument](QuadraticMenus.md#the-cost-of-a-nonpolynomial-entry) costs $O_\varepsilon((\sqrt X/T)X^\varepsilon)$ pairs per fixed $(r,s)$, except at finitely many ratios. Indeed use the cleared Bézout relation over $\mathbb Q(\theta)$, specialize $\theta=r/s$, substitute the scaled variables and clear denominators. Degrees are bounded, the nonzero integer polynomial on the right has values $X^{O(1)}$ in the box, and only finitely many ratios kill it or the leading coefficient identically. Exceptional slices cost $O(\sqrt X/T)$ by the box bound. Summing over $O(T^2)$ choices per dyadic block costs $O_\varepsilon(X^{3/4+\varepsilon})$.

## Polynomial outputs force a thin set of ratios

In the remaining case work in the polynomial ring in the large variables over $\mathbb Q(\theta)$. Identities hold by the definitions of the adjoined outputs. Discard finitely many ratios where the following rational operations in $\theta$ degenerate, treating those separately. If $P\mid K$ then any successful p divides a denominator after specialization, since $p\nmid K$ and the scaled variables are integers. Those denominators depend only on $(r,s)$ and are $X^{O(1)}$, costing $O(\log X)$ distinct primes per pair. Otherwise P is irreducible by its definite leading form and $(P,K)=1$ in the polynomial ring.

Take $g=\gcd(x,y)$ in that ring. Write
$$x=gu,\quad y=ga,\quad K=guad,\quad w=du,\quad z=da.$$
As $t=4K-P$ is coprime to g, $b=(u+Pa)/t$ is polynomial, and $B_1=gb,B_2=db$. Set $D=gd$. Then
$$P(a+b)+u=4Duab.$$
At a success the signs of $a,b,u$ agree and $D>0$. We may swap a,b for the degree argument, retaining both multiples by g and d of each coordinate. Both offsets $4Dua-P$ and $4Dub-P$ are integral at successes since they equal t and $4wB_1-P$ before a swap.

Here are the details extending [polynomial collapse](QuadraticMenus.md#why-a-polynomial-identity-collapses) over the coefficient field. Order $\deg a\ge\deg b$ in the large variables. Comparing degrees as there gives $\deg b+\deg u+\deg D\le2$. If the sum is smaller, $S=4Dub-P$ has leading part $-P_2$ and $Sa=Pb+u$ forces $\deg a=\deg b$. For b constant this gives $a=-b$, impossible at success. For b linear, D and u are constant, and $S\mid u(4Db^2+1)$ contradicts the irreducible leading form of S. With sum two, two linear factors are impossible by the same leading-form argument as before. For a sole quadratic among $u,D,b$, respectively, use
$$
S(4bDa-1)=P(4b^2D+1),\quad Sa=Pb+u,\quad
S(4uDa-P)=P^2+4Du^2.
$$
The relevant right side is irreducible. In the third case $-D$ cannot be a square in $\mathbb Q(\theta)$ because D specializes positively at success. The two conjugate quadratics over the extension adjoining $\sqrt{-D}$ have nonzero constant terms since $-14\pm2u\sqrt{-D}\ne0$. Their homogenizations have rank three. In the first case $4b^2D+1$ cannot vanish by positivity. Identically impossible sign cases give no successes.

Consequently $D$ is constant or a linear polynomial in P. Hence one of g,d, say $\gamma$, is constant in the large variables. Rescale $(a,b,u,D)$ to $(\gamma a,\gamma b,\gamma u,D/\gamma^2)$, retaining notation. Now a,b,u and S are integral at successes and the displayed identities persist.

If any of the six original multiples $ga,gb,gu,da,db,du$ or either offset is a nonconstant rational function of $\theta$ alone, its integrality restricts the ratios as below. Otherwise the rescaled entries all lie in $\mathbb Q[P]$.

* If D has degree zero, one of b,u is constant in the large variables. Its two original multiples are then rational constants. Their ratio gives the rescaled D as a rational constant too. In the u-quadratic case, S or a is constant in P by the first identity. This constant is rational, and that identity and the definition of S recover the rest over $\mathbb Q[P]$. In the b-quadratic case S must be constant since its degree is at most two and the irreducible right side has degree four. Proceed in the same way.
* If D was quadratic, b and u are rational constants and either S or a is constant by the second identity, with the same conclusion.

Restore the original orientation. Then $K=Dua$ in rescaled notation. The rescaled pair $(u,a)$ is $(x,y)$ for $\gamma=g$ and $(K/y,K/x)$ for $\gamma=d$. In the latter case the complementary pair itself works. We therefore have a quotient assignment by univariate rational polynomials in p. The auxiliary quotients for that pair are also polynomials in P since they are rational functions of P and polynomials in the large variables, by univariate Bézout. The same proof works directly over $\mathbb Q$ at each fixed ratio, with the nonpolynomial case costing $O_\varepsilon(X^{1/2+\varepsilon})$ and $P\mid K$ costing finitely many primes.

Take a fixed modulus H divisible by 8 and all resulting univariate coefficient denominators. If such a univariate rule succeeds on arbitrarily large primes square and coprime modulo H, then $K(0)\ne0$ since otherwise $p\mid K(p)$ there. As in [the square obstruction](QuadraticMenus.md#the-square-obstruction-after-collapse), substitute a large odd square $n^2$ in a successful residue modulo H with n coprime to $HK(0)$. All entries and auxiliary quotients stay positive integers, with $(n,K)=1$. But then every divisor of K has Jacobi symbol +1 modulo $t=4K-n^2$ by reciprocity, contradicting $x\equiv-n^2 y\bmod t$.

For a nonconstant rational function of $\theta$ alone, write it in reduced homogeneous coordinates $A(r,s)/B(r,s)$ of equal positive degree. At coprime pairs the gcd of the values is bounded by a fixed constant, by clearing the univariate Bézout identities in both charts. Bounded content preserves this bound. Thus at an integer value B must be one of finitely many nonzero integers. There are $O(T)$ possible pairs in a block by slicing each resulting nonzero polynomial curve.

## Removing those ratios by sieving

Use [the two progressions](QuadraticMenus.md#many-represented-primes-for-any-fixed-l) there with modulus H. Before fixing H, include among fixed pairs all $h\le C=28^2\cdot27$ as well as the finitely many exceptional ratios. For a fixed large Z, the primes supplied have $p+14=27m$ with m supported on split primes for $-14$ and with no prime divisor below Z. Indeed the primes omitted from $\Pi_{Z,D,A}$ divide $2DA\bar m$, and are already excluded by the gcd and progression conditions. Hence $h\mid C m$ implies $h\le C$ or $h\ge Z$.

For each fixed Z and all sufficiently large X the lower bound is
$$
\gg_H \frac{X}{(\log X)^{3/2}\log Z}.
$$
For the dependence on Z use [Fuchs et al., Section 3.5](https://arxiv.org/html/2504.20289v1#S3.SS5) directly. In the lower bound for $A(\mathscr M,y^{1/s})$ the integral is of order $\sqrt{s-1}$. The two-inert-prime error in their [Lemma 3.4](https://arxiv.org/html/2504.20289v1#S3.Thmtheorem4) has coefficient $O((s-1)^{3/2})$ after removing the common factors. The two products with terms $1-1/(q-1)^2$ stay between absolute positive constants because $2\not\mid D_1$ here. Choose s sufficiently close to one independently of Z, with the error thresholds allowed to depend on Z. The displayed $C_0$ is bounded below uniformly since adding a prime to $\Pi$ only increases it or leaves it unchanged. The remaining product over $q\mid D_1$ is $\gg 1/\log Z$ by Mertens.

For a remaining pair let $j=h/\gcd(h,C)$, so $j\mid m$ and $j\asymp T^2$. For $T>(\log X)^3$ just count $p\equiv-14\bmod j$ at cost $O(X/T^2+1)$ per pair. For $T\le(\log X)^3$ the cost is
$$
\ll_\varepsilon \frac{X j^{-1+\varepsilon}}{(\log X)^{3/2}}.
$$
Indeed write $p=jn-14$. For each prime $q\nmid 42j$ up to $z=X^{1/20}$ omit the class where p vanishes, ignoring $p\le z$. Also omit $n=0\bmod q$ if $(-14/q)=-1$. These are distinct classes. With $\rho(q)$ their count and $\rho$ extended multiplicatively on eligible squarefree products, Selberg's upper sieve bounds the number by
$$
\ll (X/j)\bigg/\sum_{e\le z}\prod_{q\mid e}\frac{\rho(q)}{q-\rho(q)} + O(z^6).
$$
The sum is over eligible squarefree products. The error follows even with weights bounded by their indices and residue errors bounded by the lcm. To bound the sum below restrict primes to $q\le z^\delta$ with small absolute $\delta$. In the corresponding full Euler product the weighted mean of $\log e$ is at most $\sum_{q\le z^\delta}2\log q/q<\frac12\log z$. Thus at least half its mass remains. By Mertens in fixed progressions the product is $\gg_\varepsilon(\log z)^{3/2} j^{-\varepsilon}$, since the inert primes have density one half and omitted factors at primes of j cost $O_\varepsilon(j^\varepsilon)$.

Summing over $O(T)$ pairs per dyadic block with $T\gg\sqrt Z$ gives at most
$$
O\bigg(\frac{X}{(\log X)^{3/2}}Z^{-1/4}+\frac X{(\log X)^3}\bigg)
$$
using $\varepsilon=1/4$. Choose Z large after fixing the rules and H, then let X grow. This and the earlier negligible terms leave the claimed many misses. The argument is outside Lean. It assumes no GRH, abc, or simultaneous prime-values conjecture.
