# What survives a change of index?

For $p\equiv1\bmod4$ prime and $0<u<p$, take $n=p+u=rq$. Failure of the [unit-quotient test](One.md) excludes $4u\mid r+p$. Complete Type II failure at a Mordell prime excludes $4u\mid r+1$ by [the linear test](../ESC/Remaining.lean) with $a=1$. Both statements apply to arbitrary divisors.

## Exact paired residue

Write $B=2^{v_2(n)}$. For $b\in\{1,p\}$,
$$
4u\mid r+b \quad\Longleftrightarrow\quad 4uB\mid n+bq.
$$
Indeed $n+bq=q(r+b)$. In the forward direction $r$ is odd and $B\mid q$. In reverse $q$ is coprime to $u$ since $q\mid p+u$ and $u<p$. Its odd part cancels against $4uB$, and its power of 2 divides $B$, giving the claimed divisibility. For $u$ even the cofactor targets are $-p-u$ for $b=1$ and $-1-u$ for $b=p$ modulo $4u$, using $p\equiv1\bmod4$. For odd $u$ dropping $B$ can fail. At $p=1201,u=1,q=2$, both weakened targets pass but $r=601\equiv1\bmod4$ misses both original targets.

## Reusing the same factor

Consider indices $U=u+jq<p$ with $j>0$. The divisor $q$ persists in $p+U$.

* Trying $q$ itself in the Type II test is impossible since $4U>q+1$. Any Type I hit is already represented in the fixed-$r$ row at $r=q$ in [One](One.md), with $g=(p+q)/(4U)$. The unrestricted row can succeed at a smaller index alone. At $p=1009,u=3,q=11$ the row gives $g=85$ but no larger $U=3+11j$ works. Indeed $U$ would divide 255 and be 3 modulo 11, and the only such divisor is 3.
* Trying the whole other factor $R=(p+U)/q$ in Type I requires $q=Ut-1\ge3U-1$ by [the family identity](../ESC/One.lean), impossible. In Type II, $R=4Uk-1$ gives $p+q=U(4qk-1)$. This is just the Type II test at index $q$, with divisor $4qk-1$. The identity is symmetric in $U,q$.

## Splitting the cofactor

For $p+u=qC$, try $D=qc$ with $1<c<C+j$ and $ch=C+j$. Then $p+U=Dh$. Any Type II hit $D=4Uk-1$ satisfies
$$
4kp+1=D(4kh-1).
$$
Thus $q\mid 4kp+1$ and both factors are $-1$ modulo $4k$. A Type I hit $D=4Ug-p$ satisfies
$$
D(h+1)=U(4g+1).
$$
Coprimality of $D,U$ gives $D\mid4g+1$. In particular $q\mid4g+1$. Choosing $k=g$ would require $q\mid p-1$ for these two auxiliary numbers to share $q$, since $p(4k+1)-(4kp+1)=p-1$. This is a constraint on trying to use the same $q$ in both factorizations. It imposes no such requirement on separate solutions.

None of these identities forces a hit. The open step is to make the factors satisfy the target congruences. These are paper calculations. For the fixed-index equivalences and the Type II symmetry, two independent checks covered 120,635 divisor instances across all $1\le u\le\min(200,p-1)$ at primes in the six classes below 20000 and at $131041,241921,8803369,729242089$.
