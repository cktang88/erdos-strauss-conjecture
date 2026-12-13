# A limitation of rational constructions from a quadratic representation

**Paper result.** Fix finitely many rules. Each uses two integers x,y with $p=P(x,y)$, where $P\in\mathbb Q[x,y]$ has degree two and positive-definite homogeneous quadratic part. It gives **all four** entries $a,b,u,d$ as rational functions in $\mathbb Q(x,y)$ at points where defined. Success means positive integral entries, $u<p$, and one of the [linear sieve](TypeII.md) equations
$$
\mathrm I:\quad p(a+b)+u=4udab,\qquad
\mathrm {II}:\quad pa+b+u=4udab .
$$
Try either branch and every representation. Different rules can use different P.

There is a fixed integer L divisible by 8 such that among primes $p\le X$ in unit square classes modulo L, all the rules together succeed for at most $O_\varepsilon(X^{1/2+\varepsilon})$ primes for every $\varepsilon>0$. For polynomial rules the bound is $O(\sqrt X)$.

For **each** of the classes $9,25\bmod56$, [the cited sieve lemma](https://arxiv.org/html/2504.20289v1#S3.Thmtheorem6) gives $\gg_L X/(\log X)^{3/2}$ such Mordell primes with $v_3(p+14)=3$ and every prime factor of $p+14$ split for $-14$. Thus [both primitive forms](ReservePrime.md#a-second-primitive-representation-at-odd-valuation) occur and the two linear targets for $p+14$ miss. Trying every primitive representation of either form, one at a time, cannot make a finite list of rational assignments universal.

This does not impose full Type II exclusion. The obstruction leaves room for actual factorization, floors, or two independently varying representations used jointly. A fixed affine change between representations, including either sign in the conversion at valuation three, stays within the rational setting.

## The cost of a nonpolynomial entry

Positive definiteness gives $|x|,|y|=O(\sqrt X+1)$ when $P(x,y)\le X$. Write one nonpolynomial entry as $N/D$ in lowest terms over $\mathbb Q[x,y]$, clearing constant denominators in both polynomials together. Interchange x and y if necessary so $\deg_y D>0$. By Gauss's lemma N and D are coprime in $\mathbb Q(x)[y]$. Bézout and clearing denominators give
$$
AN+BD=R(x)\ne0,\qquad A,B\in\mathbb Z[x,y],\quad R\in\mathbb Z[x].
$$
Integer values force $D(x,y)\mid R(x)$. Apart from finitely many x where R or the leading y-coefficient of D vanishes, each signed divisor gives at most $\deg_y D$ choices of y. The divisor bound gives $O_\varepsilon(X^\varepsilon)$ signed divisors because $|R(x)|$ is polynomially bounded in X. Counting the exceptional slices trivially gives the stated bound. It remains to consider polynomial rules.

## Why a polynomial identity collapses

Work over $\mathbb Q[x,y]$. Denote the quadratic part by $P_2$. It is irreducible over the reals since it has no real linear factor. If the equation fails as an identity after substitution, every success is on the zero set of a nonzero polynomial. Positive definiteness gives $|x|,|y|=O(\sqrt X+1)$ for $P(x,y)\le X$. Only finitely many vertical slices can make every coefficient in y vanish, and all other slices have boundedly many roots. This gives $O(\sqrt X+1)$ lattice points.

Suppose instead that the equation is an identity with successes on an unbounded set. All four polynomials are nonzero, and any constant among them is positive. Write $A,B,U,D$ for the total degrees of $a,b,u,d$. These are algebraic degrees irrespective of growth on the given set.

**Type I.** Swap a,b to arrange $A\ge B$. The product has degree $A+B+U+D$ while the left side has degree at most $\max(A+2,U)$ even if leading terms cancel. Thus $B+U+D\le2$. Otherwise $A+B+U+D\le U$ forces a,b,d constant, and $(4dab-1)u=P(a+b)$ then forces $U=2$, a contradiction. Put $s=4udb-P$, so $sa=Pb+u$. This makes s positive at every success. If $B+U+D<2$ then s has leading part $-P_2$ and is negative outside a bounded set. This proves equality.

Two linear factors among b,u,d are impossible. Otherwise $s_2=4u_Ud_Db_B-P_2$ is nonzero, writing subscripts for top homogeneous parts. Irreducibility of $P_2$ makes $s_2$ coprime to $P_2$ and to $b_B$. But $sa=Pb+u$ forces $s_2\mid P_2 b_B$, impossible.

One variable among b,u,d must be quadratic and the other two constant. In each case s divides an irreducible polynomial in $\mathbb Q[x,y]$.

| Quadratic variable | Identity |
|---|---|
| u | $s(4bda-1)=P(4b^2d+1)$ |
| d | $sa=Pb+u$ |
| b | $s(4uda-P)=P^2+4du^2$ |

The first two right sides have irreducible leading parts. In the third the conjugates $P\pm 2iu\sqrt d$ are irreducible over $\mathbb C$. Translate to the unique real critical point of P. Its real critical value shifted by either nonzero imaginary constant cannot be zero. The resulting homogenized conic has rank three, while a product of lines has rank at most two. Conjugation interchanges the two nonassociate factors, proving irreducibility of their product over $\mathbb Q$. Thus s and its cofactor belong to $\mathbb Q[P]$. The displayed identities and $s+P=4udb$ recover every entry in $\mathbb Q[P]$.

**Type II.** Keep the given order of a,b. Now $A+B+U+D\le\max(A+2,B,U)$. If $B+U+D>2$ then b or u is the sole nonconstant entry and the equation forces it to have degree two since a is a positive constant. Putting $s=4udb-P$ gives $sa=b+u$, so positivity again forces $B+U+D=2$. With two linear factors $s_2\ne0$ but $\deg(b+u)\le1$, impossible. For d quadratic, $sa$ is constant. For b or u quadratic respectively,
$$
s(4uda-1)=P+4u^2d,\qquad s(4bda-1)=P+4b^2d .
$$
Again the relevant right side has irreducible leading part. In all cases every entry belongs to $\mathbb Q[P]$.

## The square obstruction after collapse

Take L divisible by 8 and all coefficient denominators of the resulting univariate entries from the finite list. Suppose a collapsed identity succeeds for arbitrarily large primes p in unit square classes modulo L. All its univariate entries are eventually positive. The identity holds as a polynomial identity in p because P is nonconstant. Since $u(p)$ is a positive integer below p at successes, $u(0)\ne0$. Otherwise $p\mid Lu(p)$ and $p\nmid L$ would be impossible. Here evaluation at zero refers to the univariate polynomials. For Type I the identity at zero gives $4d(0)a(0)b(0)=1$.

Fix one successful residue $p\bmod L$. Take arbitrarily large odd n with $n^2\equiv p\bmod L$, avoiding the primes outside L dividing the nonzero integers $Lu(0),La(0),Ld(0)$ in Type I. This is possible by CRT. Substitute $n^2$ in the univariate entries. All entries are positive integers by size and the chosen residue. For Type I, n is coprime to u,a,d by reduction at every prime dividing n. Put
$$
t=4uad-z,\qquad z=n^2\text{ in I},\qquad z=1\text{ in II}.
$$
Then $tb=n^2a+u$, so $t>0$, $t\equiv3\bmod4$, $\gcd(t,ua)=1$ and $-ua\equiv(na)^2\bmod t$. The Jacobi symbol of $-ua$ modulo t is therefore 1. Yet for every odd prime $r\mid ua$, reciprocity gives $(r/t)=(-1/r)(t/r)=1$ since $t\equiv-z\bmod r$. If $2\mid ua$ then $t\equiv7\bmod8$, giving the same sign. Thus $(-ua/t)=(-1/t)=-1$, a contradiction. Together with the curve estimate this proves the upper bound.

## Many represented primes for any fixed L

Apply [Fuchs, Hsu, Rickards, Schindler and Stange, Lemma 3.6](https://arxiv.org/html/2504.20289v1#S3.Thmtheorem6) with their [Section 3.3 notation](https://arxiv.org/html/2504.20289v1#S3.SS3) and
$$
f(x,y)=5x^2+16xy+192y^2,\qquad B=27,\qquad A=-14,\qquad d=1.
$$
Write H for our fixed modulus L to reserve the letter L for the paper's local residue. This is the primitive positive form $5x^2+2x(8y)+3(8y)^2$, with discriminant $D=-56\cdot64=-2^9\cdot7$, leading coefficient coprime to twice D, and $\gcd(A,B)=1$ with even A. Take $\bar m$ to be the product of distinct primes dividing $5H$ other than 2,3,7. Choose $\ell$ equal to 4 at 5 and 1 at every other prime of $\bar m$. Thus $\gcd(\bar m,2DB)=1$ and both $\ell$ and $\ell-A$ are units modulo $\bar m$.

At $d=1$, [Table 1, row 1](https://arxiv.org/html/2504.20289v1#S2.T1) gives $\tau_7=7$ with $(L/7)=(5/7)$. [Table 2, row 11](https://arxiv.org/html/2504.20289v1#S2.T2) gives $\tau_2=8$ with $L\equiv5\bmod8$. Thus $Q=56$. Both $L=5$ and $45$ qualify. The two progressions
$$
p\equiv BdL+A\equiv121\text{ or }1201\bmod1512,\qquad p\equiv\ell\bmod\bar m
$$
are reduced, because 121 and 1201 are units modulo $QBd=1512$ and $\bar m$ is coprime to 1512.

Fix $Z>3$ sufficiently large. All parameters are fixed so the lemma's size condition $|QBdD\Pi_{Z,D,A}\bar m|<(\log X)^{15}$ holds eventually. The [constant in Section 3.5](https://arxiv.org/html/2504.20289v1#S3.SS5) is positive by the convergent Euler products there for the nonprincipal quadratic character. For each progression separately, the lemma gives $\gg_H X/(\log X)^{3/2}$ primes with
$$
m=(p+14)/27,\qquad \gcd(m,2D\Pi_{Z,D,A})=1,\qquad
r\mid m,\ r\text{ prime}\ \Longrightarrow\ (-14/r)=1 .
$$
Indeed the squarefree kernel $k(D)$ is $-14$, and each m determines its prime p. The [definition of the product](https://arxiv.org/html/2504.20289v1#S3.SS1) includes 3 since $3\nmid 2DA\bar m$, even though $3\mid B$. Hence $3\nmid m$ and $v_3(p+14)=3$. The prime 3 itself splits for $-14$.

The two residues give $p\equiv9,25\bmod56$ respectively, both $1\bmod24$. Together with $p\equiv4\bmod5$ they are Mordell classes. These are 289 and 529 modulo 840 respectively. They give unit squares modulo H by lifting at odd primes and using $p\equiv1\bmod8$ at 2. The [form argument](ReservePrime.md#the-remaining-case-as-a-quadratic-form) and conversion at odd valuation supply both primitive representations of $p+14$. This application needs only the cited sieve lemma, without passing from a genus to one particular form in that paper. The analytic bound has not been checked in Lean.

The comparison points are [Elsholtz–Tao](https://arxiv.org/abs/1107.1010v6), [the Lean project on their obstructions](https://github.com/xapqrt/erdos-tracka/tree/97cdc44de4106ee4188888c14075c3b27e3312b6) and the project's [earlier treatment of rational functions of p](FiniteEscape.md). The argument here covers rational assignments in the two representation coordinates and uses no prime-tuples conjecture.
