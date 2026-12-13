# A barrier even with several prescribed nonresidues

**Paper result.** There is an absolute $\eta>0$ with the following property. Fix any nonempty finite set $S$ of primes above 7 with
$$\sum_{q\in S}q^{-1/4}<\eta.$$
Take **any** finite integer cutoff $C\ge\max S$, allowed to depend on the entire set. There is a reduced progression of primes $p\equiv1\bmod840$ with exactly $S$ as the negative primes through $C$. For every primitive positive pair $k,u$ with $ku\le C$, write
$$F=kp+u,\qquad M=4uk.$$
On this progression every divisor of $F$ congruent to $-1$ or $-p$ modulo $M$ must split a particular cofactor $U_{k,u}$ into two nontrivial factors. The cofactor is the part of $F$ above a fixed prime cutoff $Y>C$. This assertion is unconditional. All these primes can be made solvable on a later pair.

**Assuming Dickson's conjecture** for finite admissible systems of affine prime forms, infinitely many such primes have *no* hit at any of the specified pairs. Thus no bound depending only on the first fixed number of nonresidue primes can suffice for this linear search. A bound on $u$ alone or on a short offset is a different question. These are solvable primes. This result does not impose complete QuickII failure or rule out a proof using it.

The argument adapts the counting idea of [Switch](Switch.md) and its [review](reviews/Switch.md). Here the two targets range over unrestricted linear pairs and the prescribed signs may have many exceptional prime places. The following proof is self-contained apart from standard divisor bounds, CRT and Dirichlet, with Dickson needed only at the last step.

## Counting lemma

For fixed positive integers $X,Y,Z\le T$, there are at most $T^{2/3+o(1)}$ positive tuples $x,y,n,m$ with
$$4nxym=Xx+Yy+Zn.$$
Permute the three variables and coefficients so $Xx$ is largest. Then $nym\le3X/4$ and
$$D=4nym-X=(Yy+Zn)/x>0.$$
The two smallest of $n,y,m$ have product at most $T^{2/3}$, so there are $O(T^{2/3}\log(2T))$ possibilities for them. Given $n,y$, $D$ divides $Yy+Zn$. Given $n,m$, it divides $YX+4Zn^2m$ by multiplying the first multiple by $4nm$. Given $y,m$, it divides $ZX+4Yy^2m$ similarly. Each multiple is positive and polynomially bounded in $T$. Each choice of $D$ recovers the third variable and $x$. This proves the uniform bound.

## Local calculation

Choose units $c_q\in\mathbb Z_q$ independently under normalized Haar measure conditioned on nonsquare reduction for $q\in S$. Avoid the measure-zero exact zeros $kc_q+u=0$ for every positive pair. For the calculation take $p$ matching these local units to sufficient precision, and matching 1 at all other relevant prime powers. The precise progression for a finite list comes below.

Let $h=k+u$, let $H$ be its part supported on $S$, and let $P$ be the part of $F$ supported on $S$, with valuations given by $kc_q+u$. Write
$$F=(h/H) P U.$$
At primes outside $S$ dividing $M$ or $h$, require $p\equiv1$ modulo the corresponding prime-power part of $Mh$. Then $U$ is integral. At primes dividing $M$ outside $S$, cancellation of $h/H$ gives
$$PU\equiv H\pmod{M_0},$$
where $M_0$ is the part of $M$ away from $S$. In fact $F=h+k(p-1)$ and the extra precision at $h$ permits cancellation even at 2. For $q\in S$ dividing $ku$, neither $P$ nor $h$ contains $q$, by coprimality. Modulo the full $q$-part of $M$,
$$PU\equiv H\quad(q\mid k),\qquad PU\equiv Hp\quad(q\mid u).$$
Also $(P,M)=1$ since $F$ is coprime to $ku$ and $P$ is odd.

Call a divisor unsplit if it uses none or all of $U$. For an unsplit divisor $w$, record its residues modulo $M$ as follows.

* Without $U$, write $w=dR$, where $d\mid h/H$, $R\mid P$. Put $\sigma=1$, $\beta_q=0$.
* With $U$, write $w=d_0(P/R)U$, where $d_0\mid h/H$, $R\mid P$. Put $d=d_0H$, $\sigma=-1$, and $\beta_q=1$ precisely for $q\in S$ dividing $u$, zero elsewhere.

In either case $d\mid h$. At each prime-power factor of $M$, the represented divisor is $dR^\sigma p^{\beta_q}$. Suppose it hits $-p^z$ for $z=0$ or 1. Call a prime $q\in S$ dividing $ku$ active if $\beta_q\ne z$. Let $A$ and $B$ consist of the full active prime powers in $k$ and $u$, respectively. Put $k=Ax$, $u=By$, and $T=ABR$. The three factors $A,B,R$ are pairwise coprime.

At inactive places and outside $S$, the condition forces $4xy\mid Rd+1$ or $4xy\mid R+d$ according to $\sigma=1$ or $-1$. At each active place it prescribes **one** unit class for $c_q$ modulo the corresponding power of $q$ in $AB$, since $z-\beta_q=\pm1$. Here $d$ is a unit at these odd primes because $d\mid h$. At each prime power in $R$, the condition $R\mid F$ likewise prescribes one class $-u/k$ with $k$ a unit. These are disjoint sets of places. The case $T=1$ is impossible since then $4ku\mid d+1$ but $d+1\le k+u+1<4ku$.

Set $n=(Ax+By)/d$. For some positive $m$ the two cases give respectively
$$4nxym=RAx+RBy+n,\qquad 4nxym=Ax+By+Rn.$$
Thus for fixed $A,B,R$ each case has at most $T^{2/3+o(1)}$ tuples, **independent of the cutoff**. The tuple fixes $k,u,d$, so the prescribed classes do not depend on the otherwise unspecified $H,P$. A single class modulo $q^j$ has probability at most $3/q^j$ under the chosen distribution. Each tuple therefore costs at most $3^{\omega(T)}/T$. There are at most $3^{\omega(T)}$ allocations of prime powers to $A,B,R$. Summing over the two divisor types and two targets costs in total at most
$$
O\left(\sum_{T>1,\ q\mid T\Rightarrow q\in S\ (q\ \mathrm{prime})} T^{-1/4}\right)
=O\left(\prod_{q\in S}(1-q^{-1/4})^{-1}-1\right).
$$
Here $9^{\omega(T)}=T^{o(1)}$ and the constant is absolute. For sufficiently small $\eta$ this is below one. Fix surviving units. The same local choices work for every finite cutoff.

## Actual integers

Take $Y=10(C+1)^2$. At $q\in S$ match $c_q$ deeply enough to preserve all valuations of the finitely many $F$ and all residues modulo $q$-parts of $M$. At every other prime through $Y$ impose $p\equiv1$ to precision strictly exceeding all valuations of $Mh$. Then the part of each $F$ supported through $Y$ is exactly $(h/H)P$. Indeed $F\equiv h$ to the needed precision at each such prime outside $S$, and every prime of $h$ is at most $Y$. Thus any hit $w$ has $1<\gcd(w,U)<U$. By reciprocity the signs through $C$ are exactly as prescribed, including 2 since $p\equiv1\bmod8$.

To ensure a later hit choose $J=C+1$ and a fresh prime $L>Y+JC+C$ with $L\equiv-1\bmod4J$, using Dirichlet. Impose $p\equiv-J\bmod L$. This is a unit and $F\equiv u-kJ\not\equiv0\bmod L$ for every tested pair. The pair $(1,J)$ now has the Type II divisor $L$. CRT and Dirichlet yield infinitely many primes in the reduced progression.

Finally write $p=p_0+Dv$ in this progression. The forms $p$ and $U_{k,u}$ are integral affine forms of positive slope with distinct rational roots in the $p$ coordinate, namely zero and $-u/k$. All are units at every prime dividing $D$ by the specified valuations. Outside $D$ each prime exceeds the number of forms and divides no slope, so the system is admissible. Dickson supplies simultaneous prime values. Every divisor then treats $U$ as one block, proving the conditional assertion.

## Refreshed sources

The latest [shifted-prime paper](https://arxiv.org/abs/2612.15815v1) and [Lean repository](https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/3bf815d9b2b0d058bfa353e9a12ff611e55888d8) concern averages. [Least nonresidue Fourier bounds](https://github.com/novalis78/least-nonresidue-two-shift/tree/ceec826c7461e4e798eb226294d59ffddb15f405) and [Paley clique work](https://github.com/amrehan/paley-nonresidue/tree/8f9ddd806d0c3ecbaa31b796ca5d5b6a9859a8ca) concern the size of the first negative sign. I also checked the [quarter-barrier release](https://github.com/planicrand/erdos-straus-depth-lean/tree/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8), [Adeel's current work](https://github.com/Adeel-19U/erdos-straus-lean/tree/7dc717b308d0bccffb89f13500b363450e1b2618) and [solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). No external computational or conjectural result is used in the local calculation.
