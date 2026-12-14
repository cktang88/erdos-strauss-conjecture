# A second coordinate in the norm

[Lean construction](../ESC/ScaledFrame.lean) · [Prime supply](../ESC/PrimeSeed.lean) · [Paired norms](PairedNorm.md) · [Replays](../scripts/scaled_frame.py)

## From a prescribed prime to an integral row

In the [mixed construction](MixedFrame.md), allow $t$ prime to $s$. The sufficient equations are now
$$
b^2+dt^2=Ls,\qquad (2ab)^2\equiv t^2\pmod s,\qquad p+s=4Aad.
$$
Indeed multiplying the first identity by $4a^2$ and cancelling $t^2$ shows that the congruence is equivalent to $s\mid4a^2d+1$. The three denominators are $Aad,Avd,pavd$ with $v=(A+pa)/s$. The determinant form of the last equation is
$$
pL+b^2=qd,\qquad q+t^2=4AaL.
$$
[ScaledFrame.fromProduct](../ESC/ScaledFrame.lean) checks that implication for positive $L,s$. Taking $t=1$ recovers the old rule.

For any prime $p\equiv1\bmod4$ and $0<L<p$, [PrimeSeed.supply](../ESC/PrimeSeed.lean) finds a prime $d$ of negative character modulo $p$ with $3d^2\le4pL$ and a root of $-pL$ modulo $d$. To see why the bound is unconditional, a negative prime factor of $L$ works at once. Otherwise start as in [FormExchange](FormExchange.md), using CRT, Dirichlet and quadratic reciprocity. Take the least possible prime $d$ and center the root $x$ with $2x\le d$. Write $pL+x^2=dD$. If $p\nmid x$, the other diagonal $D$ has negative character. If $x=pu$, then $D=pv$ with $dv=L+pu^2$, so $v$ has negative character. In either case a negative prime factor of $D$ works with the very same root. Hence $D\ge d$ and $3d^2\le4pL$.

**Set $L=3,t=2$ and suppose $p\equiv1\bmod24$.** The prime $d$ is odd and $2\bmod3$ by reciprocity. Lift the root to $b$ coprime to 6. Now
$$
s=(b^2+4d)/3,\qquad W=\frac{(3p+b^2)/(4d)+1}{3}
$$
are automatically positive integers, $s$ is odd, and $p+s=4Wd$. [ScaledFrame.start](../ESC/ScaledFrame.lean) proves this for an entire progression of $b$'s with a single prime $d\le2\sqrt p$. **The remaining test for this row** is to find $a\mid W$ with $(ab)^2\equiv1\bmod s$. Take $A=W/a$. Nothing ensures that a particular prime or lift succeeds.

| $p$ | $b$ | $d$ | $s$ | $a$ | $A$ | $ab\bmod s$ |
|---:|---:|---:|---:|---:|---:|---:|
| 225289 | 5 | 101 | 143 | 31 | 18 | 12 |
| 2457529 | 5 | 29 | 47 | 66 | 321 | 1 |
| 124138249 | 5 | 149 | 207 | 16022 | 13 | 1 |

The first row uses both signs since $12^2=143+1$. The last two inputs [need unscaled lengths 4 and 6](LengthMiss.md) even allowing a different triple. Lean checks these three positive witnesses. The [Python replay](../scripts/scaled_frame.py) generates them from $p,b$ alone.

The scaled rule itself fails at 9601 and 67369, even with arbitrary composite $d$ and unrestricted $b$. The replay enumerates all denominators $X$ of all sorted solutions. For $s=4X-p$, enumerate $N\mid X^2$ with $s\mid4N+1$, and all $a\mid X$ with $a^2\mid N$ and $N\mid Xa$. This is exhaustive since $X=Aad$ and $N=a^2d$. Each candidate would require $3s-4N/a^2$ a nonnegative square. No such square occurs. These are finite computations outside Lean. The [next implication](PairedNorm.md) uses the failure itself.

## Unbounded savings for a fixed unordered triple

**Paper theorem.** Fix $B\ge1$ and a positive multiple $M$ of 840. Infinitely many primes $p\equiv1\bmod M$ have an unordered triple obtained with $(L,t,b)=(3,2,1)$ for which **no** unscaled representation has length at most $B$. This includes reparametrizations and reversing the two denominators prime to $p$. Other triples at the same $p$ are unrestricted.

For each $1\le H\le B$ take a distinct prime $r_H\equiv3\bmod4$ larger than $M+4B+20$. Choose a large prime $d$ with
$$
d\equiv2\bmod3,\qquad d\equiv26\bmod49,\qquad
(4H-3)d+H\equiv-3\bmod r_H .
$$
Use class 1 at any other prime dividing $M$. All classes are units, so CRT and Dirichlet apply. Put $s=(4d+1)/3$. Then $s\equiv3\bmod4$, $7\parallel s$, and
$$
Hs-d\equiv-1\bmod r_H,\qquad (4H-3)s\equiv-5\bmod r_H.
$$
In particular $Hs-d$ cannot be a square and $r_H\nmid s$.

Choose $a$ congruent to $1\bmod(s/7)$ and $-1\bmod7$, also prime to $Md\prod r_H$. Use class 1 for any unassigned prime. Hence both signs occur and $e=(4a^2d+1)/s$ is integral. Impose
$$
adA\equiv (s+1)/4\bmod (M/4),\qquad A\equiv1\bmod a,\qquad A\equiv0\bmod\prod r_H .
$$
These are compatible since $ad$ is prime to $M$ and $a$ avoids all $r_H$. As $A$ varies, $p=4Aad-s$ is a reduced progression. At primes dividing $4ad$ use $(4ad,s)=1$, at primes dividing $M$ use $p\equiv1$, and at the $r_H$ use $p\equiv-s$. Dirichlet supplies arbitrarily large primes $p>s$. In particular $d$ can be taken below $2\sqrt p$ for those inputs, and $d\mid3p+1$ with negative character by [typeI_sign](../ESC/Remaining.lean).

Here $v=Ae-a$, $x=Aad$, $y=Avd$ and $z=pavd$. Only $z$ is divisible by $p$, since $x=(p+s)/4<p$ and $sv=A+pa$. On reversal $s'=4y-p$ satisfies $s'\equiv s\bmod r_H$ since $r_H\mid A$. This excludes the squares $Hs'-d$ too.

Finally, in the first order the data $x,y,p$ determine $N=x^2/(sy-px)=a^2d$. Any other choice $a'$ requires $(a')^2\mid N$ and $N\mid a'x$. The latter implies $a\mid a'$ since $(a,A)=1$. The former forces $a'=a$ since $d$ is prime. Hence $d$ is fixed. On reversal the same proof uses $(v,A)=(a,A)=1$ and $s'a=A+pv$. This proves the assertion for the entire triple.

**Limitation.** At $b=1$ taking $a=1$ always passes the remaining test. This can change the triple without changing $s$. The progression compares constructions and makes no assertion of global Type II failure.
