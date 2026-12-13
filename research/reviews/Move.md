# Referee check of moving a failed mark

**Pass.** Replayed [Move.lean](../../ESC/Move.lean) at SHA-256 prefix `e6c8335a4d79`. The three public theorems use only `propext`, `Classical.choice` and `Quot.sound`. I also checked [the argument](../Move.md) and ran the [control](../../scripts/move_mark.py).

For $N(u,v)=4uv-u-v$, note the strict gap
$$
N(u_0+q,v_0+q)-N(u_0+2q,v_0)=4q(u_0+q-v_0)>0.
$$
The cheaper candidate $(u_0+q,v_0)$ has both coordinates even, impossible since $A\mid L$ and $\gcd(L,w)=1$ with $w$ even force $LA$ odd. Thus equality for a changed offset requires precisely $(U,v_0)$. The lower bound keeps $n=D=1$ and $q\mid L$. It compares the auxiliary input with the failed proposal, not necessarily with $p$. The change theorem separately requires the additional divisibility at $U$.

**Progression, on paper.** The symbol calculation uses $q\equiv1\pmod3$, $q\equiv2\pmod5$ and $3p\equiv-5\pmod q$. For $q\equiv67\pmod{3150}$, both $q$ and $F$ are units modulo 840. The two linear identities in the argument give $\gcd(q,F)=\gcd(F,U)=1$, since $q>41$ and $F$ is prime to 21. The route identity then forces $\gcd(4U-1,qF)=1$. The residue for $p$ is therefore a unit even modulo $q^2F$. Dividing by 4 there is legitimate. The two quotients by $q$ reduce to $F$ and $F-2$, nonzero because their products with 15 reduce to 41 and 11.

**Strengthening on paper.** The same unbounded family can force failure of every direct pair at the starting offset. Take $q\equiv67\pmod{34650}$, a unit class giving $z\equiv4\pmod{2310}$. Write $s_0=20z+11$. Then $q<s_0<2q$, and $112s_0-20F=132$ with $s_0$ coprime to 132 by this class. Thus $\gcd(s_0,q^2F)=1$. Replace the modulus 840 carrying residue 1 by $\operatorname{lcm}(840,s_0)$ in the second Dirichlet step. Every positive direct pair $xy\mid u_0$ has $0<x+y\le xy+1\le u_0+1<s_0$. Hence $s_0\nmid x+py$. This does not enforce failure of all fixed tests.

**Independent control.** With trial division and the full factor pairs of $(pX)^2$, $X=(p+s)/4$, I found zero completions at $s=3,7,11,15,91$, testing respectively 9, 189, 27, 27 and 81 divisors. This also checks the fixed Type II case at 15 skipped in the script. Enumerating ordered pairs $xy\mid23$ gave no direct hit at 91. At 627 the only Type I divisor of $X^2$ is 33701. The example is separate from the displayed CRT class since $(w+157)/(67\cdot503)=2087\equiv10\pmod{67}$. It does have a [QuickII](../../ESC/Remaining.lean) hit at $j=5$, where $3025\mid(w+5)^2$ and $19\mid w+5+3025$. It demonstrates a local change, with no conclusion on complete Type II failure.
