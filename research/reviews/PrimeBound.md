# Prime-factor cutoff and its sharp constant

I checked [PrimeBound.lean](../../ESC/PrimeBound.lean) at SHA-256 prefix `607a4f8e5f3a`. The five public statements pass `#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`. **No gap found.** The constant 44 in the squared bound is optimal under the stated hit hypotheses. The sharpness argument below is on paper.

## Strict inequalities

Suppose $t\ge19$ and $pt+1=4dav$ with the root conditions. If $p\le7d$, the strict inequality $2ad<p$ leaves $a=2,3$. Since $t\mid a+v$, we have $v\ge t-a$, hence
$$1=4dav-pt\ge d((4a-7)t-4a^2).$$
The expression in parentheses is at least $3$ for $a=2$ and at least $59$ for $a=3$. This contradicts $d\ge11$. Thus $49d^2<p^2$.

The key strict inequality from [Encounter](../../ESC/Encounter.lean) is $4dv^2<p^2$. Indeed equality $t^2=4da^2$ would imply $t\mid1$. So $(pt+1)^2<(t^2+1)p^2\le4da^2p^2$, where the first strict inequality follows from $3t<p$. This proves the desired inequality by cancellation. Every prime factor of $K=dav$ is bounded by $d$ or $v$ because $a<v$. The factor need not be the original seed or have negative character.

If $pt_0+1=4qm$ and $m+pj=rh$, then $4r\mid p(t_0+4qj)+1$. For a surviving row, $44r^2<p^2$ and $pj<rh$ imply $44j^2<h^2$, also at $j=0$ since $h>0$. This uses no equality between the seed $q$ and the least nonresidue. A failed bound excludes every `HitAt` at the actual offset $t\ge19$. Excluding arbitrary opposite pairs this way additionally requires [Core and failure of First](../../ESC/Unitary.lean). The equivalence `need_iff` uses these assumptions to normalize the row in the same offset. The branch at 11 remains separate.

## Finite counterexample to 45

Take
$$
p=5430889,\quad d=q=11,\quad t=63695,\quad s=63743,\quad a=9606,\quad v=r=818429.
$$
I checked primality of $p,r$ by trial division through their integer square roots. The prime $p$ is 289 modulo 840. Both $11,r$ have character $-1$ by modular exponentiation. We have $v=13t-a$, $p=44a\cdot13-s$, $st=44a^2+1$, $22a<p$, $\gcd(a,v)=1$ and $pt+1=44av$. Hence this is a hit. With $t_0=27,m=3332591,j=1447$, we have $t=t_0+44j$ and $m+pj=ra$. Both inequalities
$$44r^2<p^2<45r^2,\qquad 44j^2<a^2<45j^2$$
hold. No full failure hypothesis is asserted here.

## Sharpness over the reals

Use the Pell progression
$$x+a\sqrt{44}=(63719+9606\sqrt{44})(199+30\sqrt{44})^n.$$
The norms are 577 and 1. Restrict $n$ to positive multiples of the order of the unit modulo $9240=840\cdot11$. This order exists because the unit is invertible in a finite ring. Thus $x,a$ retain the initial residues. Set $t=x-24,s=x+24$. Then $ts=44a^2+1$, $t\equiv3\pmod4$, $t^2<44a^2$ and $\gcd(t,a)=1$.

At each such step choose arbitrarily large $k\equiv13\pmod{840}$ with $v=kt-a$ prime. Dirichlet's theorem applies since $13t-a\equiv269\pmod{840}$ is a unit and is coprime to $t$. Let $p=44ak-s$. Then $p\equiv289\pmod{840}$ and $p\equiv2\pmod{11}$, so $J(11,p)=-1$ by quadratic reciprocity. Choose $k$ large enough for $a<v$ and $22a<p$. All conditions of `HitAt` hold, including $pt+1=44av$. The general $p$ need not be prime, which the theorem `small` does not require.

As $n$ tends to infinity,
$$
\frac{p}{v}=\frac{44a}{t}-\frac{1}{tv}\longrightarrow\sqrt{44},\qquad
\frac{a}{\lfloor t/44\rfloor}\longrightarrow\sqrt{44}.
$$
Take $q=11$, $r=v$, $j=\lfloor t/44\rfloor$, $t_0=t-44j$ and $m=(pt_0+1)/44$ for the second limit. This rules out every larger constant under the current hypotheses. Strengthenings using additional failure or primality conditions require a separate argument.
