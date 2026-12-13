# Referee check of the two signs

**Pass under the stated row convention.** I replayed [DoubleSign.lean](../../ESC/DoubleSign.lean) at SHA-256 prefix `0a6d966c9eb1` and checked the [paper](../DoubleSign.md) at `221bb6a7d71b`. The four public theorems use only `propext`, `Classical.choice` and `Quot.sound`. The construction with arbitrary multiplicities and the infinitude of primes on progressions remain paper arguments.

## Scope and examples

* The Lean exclusion for $q>s$ works for all positive ordered factors and needs no primality. The overlap theorem uses $s\equiv3\pmod4$. In its small case, $p=61$, $s=31$, $q=23$, $(a,b,d)=(1,3,2)$ give $p+s=92$, $1+3p=184$ and $4q+1=3s=93$. Thus excluding the small case would lose a real overlap.
* The paired theorem requires prime $q$ and permits composite $p$. Its route has $u=j$, $n=D=A=1$ and $L=q$. The condition $q\mid M+j$ alone would not allow cancellation against $M$ without controlling $j$. Here $j<q$ follows from the auxiliary mark and the positive complementary factor congruent to 3 modulo 4.
* I independently obtained the step $1074533880=840\cdot43\cdot71\cdot419$ and gcd 1 with $156955681$. The initial term is 5 modulo 43, and the two quotients $(p+43)/(4q)$ at that term are 552661 and 93649. The residues of $4q+1$ modulo 43 are 27 and 0. Thus the two primes have different outcomes despite agreement of both signs. Dirichlet's theorem applies to the progression.

## Arbitrary multiplicities

The paper's direct transfer lemma uses **odd** $s$ as stipulated by $s=4j-1$. In $a=k+b(s-4dak)$ with $0<k<b$ the parenthesis cannot be negative and oddness rules out zero. Hence $b<a$ and $4da<s$, so $q+1=4dab<s^2$. The oddness condition matters if this lemma is quoted separately. For $s=16$, $p=773$, $q=263$, $(a,b,d)=(2,33,1)$ all the displayed divisibilities and the size bound in that lemma hold but $16\nmid264$.

The field root count covers every exponent through $2nh$, including the largest possible absolute difference of two exponent sums. Exponent zero is harmless since $s\ge43$. The choice of $c$ works because pairing the divisors of $j^2$ leaves at most $2j-3$ after omitting $j-1$ and its would-be partner. Here $j\equiv11\pmod{210}$, so $j$ is odd and coprime to 840. Also $4M\equiv-2\pmod j$, forcing $\gcd(M,j)=1$. All CRT moduli are pairwise coprime and the specified prime-power residues are units. Exact valuations at the first $n$ primes survive division of $p+s$ by 4. The direct transfer argument is restricted to products dividing $Q^h$ because $Q^{2h}$ need not divide $p+s$.

As a separate arithmetic test I took $n=h=2$, $s=883$, $j=221$, $r=c=2$, $(q_1,q_2,q_*)=(836203,850331,815671)$ and
$$
p=909583514729020709269855290079717176513959238853081.
$$
SymPy's primality test accepted this sample. I checked the characters and exact valuations, all 25 divisors of $Q^4$ and their pairwise sums, and all ordered direct tests at $s$ and the eight nonunit divisors of $Q^2$. Only the separately supplied prime is needed to give the claimed auxiliary success. This finite check is independent of the proof by Dirichlet and supplies no assertion about unprescribed factors or other rows.
