# The cost of moving a failed mark by one unit of error

[Lean](../ESC/Move.lean) · [Example](../scripts/move_mark.py) · [Exchange](Exchange.md)

Consider the auxiliary route with $n=D=1$, $p=4w+1$ and $w$ even. Its input is $N=LA$, where $A\mid L$, $L\mid w+u$, $(L,w)=1$ and the mark is $(4u-1)v=u+N$.

Let $q=15z+7$ be prime and put $u_0=5z+3$. Suppose $q\mid w+u_0$. Trying $L=q,A=1,v=1$ at this offset gives exactly
$$
(4u_0-1)-(u_0+q)=1.
$$
In particular the proposed mark fails by one. Since $0<u_0<q$ the coprimality condition holds. For prime $p\equiv1\bmod4$ larger than $q$, the shared prime is negative. Indeed $3p\equiv-5\bmod q$, so $(q/p)=(-15/q)=(q/3)(q/5)=-1$.

**There is no descent retaining this prime and $n=D=1$.** Even allowing arbitrary other factors and multiplicities, every successful auxiliary route with $q\mid L$ has
$$
N\ge q(16z+9)>q^2,\qquad
u\ne u_0\ \Longrightarrow\ N\ge q(112z+55).
$$
The second bound is sharp. In particular, arbitrary moves using only the original $L=q$ cannot succeed. This does not obstruct changing $nD$, discarding $q$ or using the direct branch.

## Why the bounds hold

Lean proves both residue constraints. Since $q$ divides both $w+u_0$ and $w+u$, we have $u\equiv u_0\bmod q$. Now $v\equiv v_0=12z+6\bmod q$ follows by cancellation from
$$
(4u_0-1)v_0=u_0+q(16z+9).
$$
Both representatives are positive and below $q$. The expression $N=4uv-u-v$ is increasing in each positive argument. For a changed offset we must have $u\ge u_0+q$. If $v=v_0$, then $v$ is even while $N$ is odd by coprimality with $w$, so $u$ is odd. The step $u_0+q$ is even. Thus $u\ge u_0+2q$. If $v\ne v_0$ then $v\ge v_0+q$, giving an even larger bound. These are the three cases of the checked cost theorem.

## An exact passage to a different offset

Write $U=u_0+2q=35z+17$ and $F=112z+55$. Test the cofactor $F$ at $w+U$. Since $q$ already divides this number, if $F\mid w+U$, $(F,q)=1$, $(qF,w)=1$ and $U\le w$, then the checked change theorem supplies the route
$$
u=U,\quad v=v_0,\quad L=qF,\quad A=1,\quad (4U-1)v_0=U+qF.
$$
This gives a solution at $p$ and attains the changed-offset lower bound. No successful mark was assumed.

The test is attained at arbitrarily large shared primes, **on paper by Dirichlet**. Choose primes $q\equiv67\bmod3150$ so $z\equiv4\bmod210$. Then $F\equiv503$ and $U\equiv157\bmod210$. The identities $15F-112q=41$ and $35F-112U=21$ imply $(q,F)=(F,U)=1$. Also $(q,U)=1$ and $(4U-1,qF)=1$ by the displayed route identity. Prescribe
$$
p\equiv1\bmod840,\qquad p\equiv 1-4U+4qF\bmod q^2F .
$$
These are compatible unit classes, giving arbitrarily large prime inputs. Then $w+U$ is a multiple of $qF$ and $(w+U)/q\equiv F\bmod q$. Since $15F\equiv41\bmod q$, neither $F$ nor $F-2$ vanishes modulo $q$. Thus the exact valuation of $q$ in both $w+U$ and $w+u_0$ is one. The starting proposal fails on the entire progression. This argument does not say that every other proposal at $u_0$ fails there.

For a stronger finite control take $p=281335321$, $q=67$, $u_0=23$ and $U=157$. Then
$$
w+23=43\cdot67\cdot24413,\qquad w+157=67\cdot503\cdot2087.
$$
The script checks all four early filters and exhausts the direct, fixed Type II and fixed Type I tests at $s=91$. All fail. The route at $s'=627$ has $v=54,N=33701$. The example and progression are outside Lean. The three public theorems use only the standard three axioms. It remains open how to force an appropriate new cofactor at an arbitrary surviving prime.

I checked the [cross-shift project](https://github.com/linsen69/erdos-straus-cross-shift/tree/988ce4e1df43a880c86da108c748172ec165fb52), [Adeel's updated Lean tables](https://github.com/Adeel-19U/erdos-straus-lean/commit/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Pasky's compression](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md), [Tne-max notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and [latest exceptional-set revision](https://arxiv.org/abs/2611.14167v2). The arithmetic above uses local results.
