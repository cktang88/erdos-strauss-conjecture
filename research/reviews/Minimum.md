# Referee check of the minimum and transfer

**Pass.** I replayed [Minimum.lean](../../ESC/Minimum.lean) at SHA-256 prefix `bc34f62ec1c1` with axiom prints for all 17 theorems, including both private lemmas. The only Lean axioms were `propext`, `Quot.sound`, and for some theorems `Classical.choice`. The [note](../Minimum.md) at prefix `c6b0edc5d38e` gives the correct hypotheses.

## Which transfers survive?

The gcd cancellation is valid even for common prime powers, and $T_M(\rho)\mid N$ applies to every route encoding the same $\rho$. The mark at index $k$ for a divisor borrowed from an earlier square indeed requires both $\rho\mid(k-j)^2$ and $4k-1\mid4\rho+1$. Each condition is indispensable in the reconstruction. The lower bound $3k-1$ follows from $4k-1\le k+\rho$, since $k+\rho$ is positive.

Trying to find a pair attaining the spacing bound led to [UniqueMark](../UniqueMark.md). Its Vieta descent proves that a fixed $\rho$ can never be marked at two distinct positive indices. This strengthens the spacing conclusion and preserves the use case of **transfer_iff** where the divisor was unmarked on the first row.

## Every target in a divisibility interval occurs

The following refinement is on paper. At a marked index $1\le j\le M$ put $X=M+j$, $G=\gcd(M,j)$, $C=\gcd(\rho,G)$ and
$$
T=\rho/\gcd(\rho,M^2),\qquad U=\gcd(\rho/C,(X/C)^2).
$$
Then **ViaAt** at the given $(M,j,\rho)$ is equivalent to $T\mid N\mid U$.

For necessity the lower divisibility is proved in the module. For any route put $c=nD$. Then $G=c\gcd(w,u)$, $\rho=cnN$, and $N=LA$ is coprime to $w$ because $A\mid L$ and $\gcd(L,w)=1$. Thus $C=ce$ with $e=\gcd(n,w,u)$. This gives $N\mid\rho/C$, and $N\mid(w+u)^2$ implies $N\mid((w+u)/e)^2$ by coprimality with $e$.

Conversely take $w=M/C$, $u=j/C$, $n=\rho/(CN)$, $D=C/n$. The condition $T\mid N$ gives $n\mid C$ because $\rho/(CT)=\gcd(\rho/C,C)$ from the minimum construction. We have $N\mid(w+u)^2$ and $\gcd(N,w)=1$. Indeed a prime dividing both would divide $u$ as well, contradicting $\gcd(\rho/C,G/C)=1$. The same splitting into $L,A$ and construction of $v$ as in **Marked.attain** now give a route.

## Checks and scope

I independently enumerated $1\le j\le M\le250$. For each row I generated $\rho$ by testing divisors of $X^2$ and separately generated routes by enumerating $c\mid G$, $L\mid X/c$ coprime to $M/c$, $A\mid L$, $n\mid c$ with $4j-1\mid j/c+nLA$. The 31,375 rows yielded 4,278 routes and 3,287 distinct marked triples. Every predicted target set agreed, 254 had more than one target, and none repeated a marked divisor at another row of the same input. For instance $(M,j,\rho)=(76,12,176)$ admits exactly $11,22,44$.

At $M=135$ direct divisor enumeration gives the singleton $2156$ at $j=19$ and the singleton $98$ at $j=33$, with the stated minima. Both are coprime to $135$. Thus the first mark must change divisor to make the target smaller than 541. The second one uses $98\mid14^2$ and $131\mid393$. These checks are independent of the proof of existence in **descent_541**.

The condition $(k-j)^2<p$ in **descend_of_factor** guarantees a target below $p$. It need not strictly improve the old minimum. For example taking both starting and ending divisor equal to $98$ at the same indices $19$ and $33$ satisfies the hypotheses with the starting divisor unmarked and minimum unchanged. None of these arguments guarantees a suitable subfactor or an initial marked divisor for every input.
