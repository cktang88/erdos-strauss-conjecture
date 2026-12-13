# Referee report on the two power windows

**Pass.** I replayed [JointRow.lean](../../ESC/JointRow.lean) at SHA-256 prefix `7bac98f8fda6` and checked [the note](../JointRow.md) at `6bab478d0e3e`. All eight public theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The prime families, examples beyond `example59`, and extension below are paper arguments.

## Checks

For a miss at $q$, $h<b<d-h$. The two integral gap conditions give $d-h\le b+t\le d+h$. This argument uses a period, with no need for the period to be minimal. For the converse about covering every position one needs exact order and $0\le t<d$. Then the two centers $0,-t$ have cyclic gaps $t,d-t$, and any gap longer than $2h+1$ has the first uncovered point $h+1$ steps from its start. This also handles coincident centers by counting the full turn as one gap. I independently checked every $d\le75$, $0\le h\le d$, $0\le t<d$. Sharpness for the two windows says nothing about the other available divisors.

In the prime progression, $d\ge5$ is odd and $h=\lceil(d-2)/4\rceil$ has $2h+1<d\le4h+2$, so $b=h+1$ does miss the first window. The three CRT moduli are coprime. The prime progression has residue 1 modulo 840, nonzero residue modulo $s$, and residue $-s$ modulo $q,a$. The sign transfer follows from $(q/p)=(p/q)=(-s/q)=(q/s)$ by reciprocity since $s\equiv3\bmod4$. The progression asserts a direct **window** miss, allowing other direct divisors.

For the control at $s=59$ I verified primality by trial division, both powers $3^8=-q$ and $3^{22}=-p$ modulo 59, and the stated 25 classes by direct enumeration. Among $r=3^i$, $0\le i\le14$, neither direct target occurs. Only the one-copy reflected target occurs, exactly at $i=14$, with quotient $4721682143$.

## Six windows from the same cofactor

There is a stronger consequence on paper. Let $a$ have order $d$ and write
$$
W=a^h c,\qquad 4\equiv a^w\pmod s,\qquad c\equiv a^\ell\pmod s,\qquad t\equiv h+\ell+w\pmod d
$$
so $4W\equiv a^t\bmod s$. The ratio set $r/W$ with $r\mid W^2$ contains **all** powers with exponents in
$$
[-h,h]+\{0,\ell,-\ell\}\pmod d.
$$
Indeed the corresponding divisors are $a^{h+i}c^{1+j}$ for $|i|\le h$, $|j|\le1$, even when $a,c$ share primes. Thus either the direct two-copy test or the reflected one-copy test succeeds for every $b$ if the cyclic gaps of
$$
\{0,\ell,-\ell,-t,-t+\ell,-t-\ell\}
$$
are at most $2h+1$. The first three centers test $-q=a^b$, the second three $-p=a^{b+t}$, and the ratio set is inversion invariant.

For any fixed $0<\epsilon<1/24$, **every sufficiently large prime $s\equiv3\bmod4$** admits this coverage with $d=(s-1)/2$ and $h=\lceil(1/12+\epsilon)d\rceil$. Take $t=\lfloor d/2\rfloor$. To choose a generator $a$ of the squares with the right exponent $w$, let $n$ be the order of 4 modulo $s$. Then $n\mid d$ and $n\to\infty$ since $s\mid4^n-1$. Choose $k$ coprime to $n$ with
$$
|k/n-(1/4-\epsilon)|<\epsilon/4 .
$$
Inclusion-exclusion in that interval gives $(\epsilon/2)\varphi(n)+O(2^{\omega(n)})>0$ for large $n$. Put $w=(d/n)k$. Relative to any generator $g$ of the squares, $4=g^{(d/n)e}$ with $(e,n)=1$. Choose $j\equiv e/k\bmod n$ coprime to $d$ by CRT at the primes of $d$ absent from $n$. Then $a=g^j$ has $a^w=4$, and we may take a prime representative $a>7$ by Dirichlet. The exponent $\ell=t-h-w$ differs from $d/6$ by at most $\epsilon d/4+2$. The six centers therefore differ from successive sixths of the circle by at most $\epsilon d/4+3$, giving maximum gap at most $d/6+\epsilon d/2+6<2h+1$ eventually. The CRT construction in the note realizes the required $W$ and arbitrarily large primes $p$ with $b$ chosen near $d/2$ to miss all three direct windows. The asymptotic constant $1/12$ cannot be lowered for coverage by just these six windows, since their total size is at most $6(2h+1)$.

### Example where both original windows fail

Take
$$
s=107,\quad d=53,\quad a=37,\quad h=4,\quad c=579=3\cdot193,\qquad
W=1085139219,\quad q=36671,\quad p=159172561199689 .
$$
Both $p,q$ are prime by trial division, $p\equiv289\bmod840$, $p+s=4qW$ and $(q/p)=-1$. Here $(w,\ell,t,b)=(14,9,27,31)$, and $b+t\equiv5\bmod53$. Neither $31$ nor $5$ lies in $[-4,4]\bmod53$. The largest of the six gaps is 9. Indeed $r=37^8=3512479453921$ gives $4qr+1=107\cdot4815182581485495$. Enumerating $3^i193^j37^k/W$ modulo 107 for $0\le i,j\le2$, $0\le k\le8$ gives 43 classes, missing both $-1$ and $-q$. Thus every direct mark fails on this row.

This improves the repeated-factor sufficient condition for specially aligned shifts. It still requires supplying the row at an ordinary input.
