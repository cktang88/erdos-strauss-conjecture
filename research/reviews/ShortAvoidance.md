# Simultaneous avoidance of a short link and the dual tests

**Pass, with a stronger separation.** The original proposal excludes the [specified template](ShortLink.md) at $s<N$ while every dual test with $4i-1\le N^{2-\delta}$ fails. Both conclusions hold. In fact one can prescribe **any finite function $S(N)\ge N$** in place of the first cutoff. There is no corresponding assertion for the full fixed row. The following proof is on paper, using the checked [shared-factor bound](../../ESC/ShortLink.lean).

Fix $0<\delta<1$. For every sufficiently large prime $N\equiv3\bmod4$ choose $v$ among the nonzero square residues modulo $N$ whose least representative is not 3 modulo 4, omitting 1. At least $(N-1)/2-\lfloor(N-1)/4\rfloor-1$ choices remain. We will impose $p\equiv-v\pmod N$. In the original proposal $v=u^{-1}$ and the condition on the representative was applied to $u$. That works for $s<N$, since $Q=N$ would then require $s\equiv u\pmod N$, and $Q>N$ would divide $s+1\le N$. For the stronger claim apply the condition to $v$ itself.

## The dual row

For each $w=4i-1\le N^{2-\delta}$ divisible by $N$ and each $r\mid i^2$, discard $v\equiv4r\pmod N$. This costs at most
$$
O_\delta(N^{1-\delta}N^{\delta/2})=o(N)
$$
classes because $i^2<N^4$ and $\tau(n)\ll_\delta n^{\delta/8}$. The divisor estimate follows by bounding $a+1\le2^a\le\ell^{a\delta/8}$ for all sufficiently large primes $\ell$, absorbing the finitely many remaining prime-wise maxima into the constant. Thus many $v$ remain.

Require $p\equiv1\pmod m$ for every $m\le 2NS(N)$ not divisible by $N$, and $p\equiv1\bmod8$. If $N\nmid w$ then $p\equiv1\pmod w$. Every prime $f\mid i$ has Jacobi symbol $+1$ modulo $w$ by $w\equiv-1\pmod{4f}$, quadratic reciprocity and the supplement for 2. Hence $J(4r\mid w)=1$, whereas $J(-1\mid w)=-1$. This excludes $w\mid p+4r$. The discarded residues cover all $w$ divisible by $N$.

## Arbitrarily prescribed link cutoff

Assume $s,t\equiv3\bmod4$ positive, $s\le S(N)$, $Q\ge N$ prime,
$$
4Q\mid sp+1,\qquad 4NQ\mid p+t,\qquad kt=NQ\pm b,\qquad 0\le b<N.
$$
Here $k>0$. If $Q=N$, then $t\le N^2+N$, $t\equiv v\pmod N$ and $t\equiv3\pmod4$. There are at most $N/4+2$ such $t$, each forbidding only one of the $N$ lifts of $p\equiv-v\pmod N$ to modulus $N^2$ via $p\equiv-t\pmod{N^2}$. Choose a lift avoiding them.

For $Q>N$, the checked bound gives $Q<3sN/2\le 2NS(N)$. Thus $p\equiv1\pmod{4Q}$ by the separate congruences modulo 4 and $Q$. Write $t=4lQ-1$ with $l\ge1$. Then
$$
(4lk-N)Q=k\pm b,\qquad
k\le\frac{NQ+N}{4Q-1}<Q.
$$
The coefficient on the left is 1 modulo 4 and has absolute value below 2. It must equal 1. Hence $4lk=N+1$ and $Q=k+b$, so $0<Q-N<k$. Now
$$
t\equiv4l(Q-N)-1\pmod N,
\qquad 3\le4l(Q-N)-1\le N-4.
$$
This least representative is 3 modulo 4, contradicting $t\equiv v\pmod N$.

## Existence and scope

The combined CRT class is reduced. Dirichlet's theorem gives infinitely many primes $p$ in it, all 1 modulo 840 for sufficiently large $N$. Every prime below $N$ has positive character at $p$ by reciprocity and the supplement for 2, whereas $(N/p)=(p/N)=(-v/N)=-1$. Thus $N$ is exactly the least positive nonresidue.

One may also choose a fresh prime $L>2NS(N)$ in class 3 modulo 4 and impose $p\equiv-1\pmod L$. Then $i=(L+1)/4$, $r=i$ gives a dual hit at $w=L$ with $3i^2\le(p-1)/4$ for sufficiently large $p$. This verifies compatibility with an actual solution. The prescribed cutoff is chosen **before** $p$. It need not be large in terms of $p$, and the proof does not exclude fixed-row hits, links with $Q<N$ or other tensor configurations.
