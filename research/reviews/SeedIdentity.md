# Review of the simultaneous seed calculation

**Pass on paper** for [SeedIdentity](../SeedIdentity.md) at SHA-256 prefix 0b3eb415a16e. There is a converse for fixed candidate factors. It clarifies the role of a bound or an independent choice of parameters.

## Algebra and control

The two resultants give the exact equalities
$$
G=\gcd(X,n(t-p)),\qquad H=\gcd(Y,9n(mp+B)).
$$
Indeed $pn-6E^2=X(U+E)$ and $9pn-49E^2=Y(3U+2E)$. The stated coprimality assumptions suffice for each cancellation. From $ms=4b+B$ and $b\mid mp+B$ we get $b\mid p+s$. The congruences at $4h^2$ and $\gcd(b,4h)=1$ combine this into $4bh^2\mid p+s$. Thus $0<bh^2<p$, and multiplying $b$ by $h^2$ preserves the sign at $p$. The norm identity uses $t^2=vh^2B$. The [Lean interface](../../ESC/NormReroute.lean) accepts composite trial multipliers and permits $v=3$ even when $3\mid q$.

For $\Delta=mC-12A$, expansion using $Y=3X+E$ gives $\Delta s=BC+4E$ and $\Delta b=3AB+mE$. Both right sides are positive. Multiplying by $b$ and $s$ respectively gives the two inequalities since $\Delta\ge1$. In fact $b>2mE$ alone implies $bs<6BX$. The asymptotic obstruction has the stated large-factor hypotheses.

I recomputed the control with integer arithmetic and a separate primality check. The four gcd inputs in order are $9475706,345026208,28427149,9316098743$, giving $214,73$. I checked the seed equation, the coprimalities and both congruences modulo 36. Euler's criterion gives $p-1$ for both $73$ and $657$. The outputs are
$$
(A,C,\Delta)=(88558,389413,884369),\quad
W=8021,\quad (p^2+4qv)/s=4152594914135.
$$
The big positive $\Delta$ in this example illustrates that a small difference is an additional restriction.

## Exact scope when the auxiliary parameters are free

Fix $p,E,U,n,h,v$ as in the paper, and fix $s\mid X$, $b\mid Y$ with $0<s<p$, $\gcd(s,n)=\gcd(b,9n)=1$, symbol $(b/p)=-1$, $\gcd(b,4h)=1$ and the paper's two congruences modulo $4h^2$. Then existence of positive $j,m$ passing **all** its remaining tests is equivalent to
$$
4bh^2\mid p+s,\qquad s\mid p^2+4bh^2v .
$$
Only the reverse direction needs proof. The row implies $\gcd(s,bh)=1$ and the norm gives $\gcd(s,v)=1$. Choose positive $j$ with
$$
j\equiv p(vh)^{-1}\pmod s,\qquad j\equiv1\pmod b
$$
by CRT. The norm yields $s\mid vh^2(vj^2+4b)$, so $m=(vj^2+4b)/s$ is a positive integer. Since $b$ is coprime to 6, $ms\equiv v\bmod b$ gives $\gcd(m,b)=1$. Now $p\equiv t\bmod s$ and $mp+B=m(p+s)-4b$ give both required gcd divisibilities by the exact identities above.

More precisely, once the row and norm hold the allowed $j$ are exactly the positive integers in the first class coprime to $b$. This follows by reducing $ms=4b+vj^2$ modulo $b$. For the control the least positive representative is already $9$, coprime to $73$. A way to strengthen the test would be to derive such a small representative and the cofactor equality independently of the norm. The unrestricted converse supplies no such selection.
