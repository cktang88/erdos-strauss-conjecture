# Independent review of the cofactor 7 Pell family

**Pass.** I replayed [SurfaceDescent.lean](../../ESC/SurfaceDescent.lean) and checked [the note](../SurfaceDescent.md) and [the script](../../scripts/surface_descent.py) at SHA-256 prefixes 8610d317f518, 0c8770073308 and 1d451fdf03c1. The five public Lean theorems use only subsets of propext, Classical.choice and Quot.sound.

## Orbit and interpretation

Writing $D=264^2-7\cdot77=69157$, the matrix
$$
M=\begin{pmatrix}U-264V&77V\\-7V&U+264V\end{pmatrix}
$$
has determinant $U^2-DV^2=1$ and preserves $7A^2-528AB+77B^2$. The branch $A\le B$ implies $528AB\le84B^2+1\le85B^2$, hence $264A\le77B$. The first coordinate subtraction is therefore exact in the natural numbers. The second increases strictly and the matrix is the identity modulo 7. The seed gives $L\equiv1$ and $4r\equiv4s\equiv3\bmod7$. Expansion verifies the product, divisibilities and sum.

Unboundedness applies to integer labels $L$. Lift.prime also requires prime $L$, prime $p\equiv1\bmod12$, $p\equiv4\bmod7$ and $L\mid p^2+44$. For composite $L$, Lift.dual requires one global orientation. I independently used the two factors $2972033$ and $L/2972033$ of the seed to construct a mixed CRT root obeying $p\equiv4\bmod7$ and neither orientation. This residue check has no primality assertion. The first two orbit labels are coprime.

## The 11-adic argument

In the rational coordinate ring setting $L=0$ gives $528AB=1$. Thus $\theta=1/A=528B$ and the quotient is $\mathbb Q[\theta]/(\theta^4+25344)$ with $25344=11\cdot48^2$. Eisenstein gives degree and ramification index four at 11. Here $\theta^2/48$ squares to $-11$. Since $D=11\cdot6287$, adjoining $\sqrt D$ amounts to adjoining $\sqrt{-6287}$. In fact $-6287\equiv5\equiv4^2\bmod11$, so Hensel's lemma supplies that square root already in $\mathbb Q_{11}$. Hence the compositum of the two quadratic fields has ramification index two, ruling out its equality with the quartic. The compositum of the quartic with $K=\mathbb Q(\sqrt D)$ retains ramification index four and has degree four over $K$.

For $z=264B-7A+B\sqrt D$, the conjugate expression is $-7/z$. The valuations of $264B,-7A,B\sqrt D$ are $1/4,-1/4,-1/4$. Both factors have valuations at least $-1/4$, and at least one attains this because their difference is $2B\sqrt D$. Their product is a unit. Thus $v(z)=\pm1/4$. Under $z=\gamma t^j$ with $v(\gamma)=0$, a nonzero root has $v(t)=\pm1/(4j)$. Conversely $t$ recovers $B=(z+7/z)/(2\sqrt D)$ and hence $\theta$. The value-group index forces degree at least $j$ over $K(\theta)$, giving degree at least $4j$ over $K$. Clearing the Laurent denominator gives a nonzero polynomial of degree at most $4j$ and nonzero roots exist by the quartic construction. Irreducibility follows. These paper arguments leave arithmetic compositeness possible.

## Independent finite and modular checks

I reran the supplied search. Separately I computed complete quotients using only the convergent denominators, reconstructed $|X|$ by integer square root from $(1936C^2-539)B^2-7k$ at each possible index, and imposed the lift conditions on $h,r,s$ directly. The specified cutoffs gave 358 distinct labels from 230 different $C$. The smallest label was 5946950288189701716798513 at $C=1020,k=60,H=17$. The largest bit length was 3599. Each label exceeded 2 and failed the base-2 Fermat test.

There are explicit infinite composite subsequences of the checked orbit. Number the seed by 0. Modulo 31 the seed is $(20,20)$ and the matrix rows are $(5,16),(7,4)$. The vector returns to its negative at step 16 and $31\mid L_2$. Modulo 47 the seed is $(8,12)$ and the rows are $(20,34),(14,45)$. The vector returns to its negative at step 8 and $47\mid L_4$. Thus the index classes $2\bmod16$ and $4\bmod8$ exclude primality, covering $3/16$ of the indices.

## Realizing full orientations on prime inputs

On paper, infinitely many of the labels admit infinitely many prime inputs of the relevant residue classes, even without primality of the label. Because $M$ is invertible modulo 5, one can return periodically to the seed modulo 5, keeping $L\equiv3\bmod5$. The equation $7L+1=528AB$ excludes factors 2, 3 and 11, and $L\equiv1\bmod7$. Also $r\mid h^2$ and $4h-7L=1$ imply $\gcd(r,L)=1$. For each such label prescribe
$$
p\equiv361\bmod840,\qquad p\equiv13\ \text{or}\ 17\bmod44,\qquad p\equiv-4r\bmod L .
$$
The first two conditions agree modulo 4, and each choice gives a reduced CRT class. Dirichlet's theorem supplies infinitely many primes in it. They have $p\equiv4\bmod7$, $(11/p)=-1$, and the selected global orientation gives the dual hit. The usual transfer to the short Type II test applies. This construction chooses $p$ after the label. It gives no label at a prescribed input and no example satisfying Core.
