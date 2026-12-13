# Review of large-prime G witnesses

I checked Adeel-19U's [enumeration](https://github.com/Adeel-19U/erdos-straus-lean/blob/104d1d86c80fabe5644eb4b34c292431d59daa9e/optimality/Optimality/GTable.lean#L98-L107) and [general soundness argument](https://github.com/Adeel-19U/erdos-straus-lean/blob/104d1d86c80fabe5644eb4b34c292431d59daa9e/optimality/Optimality/GGeneral.lean). The following corollary checks out on paper. I read their Lean source without rebuilding it.

Suppose $p\equiv1\pmod{24}$, $t\equiv3\pmod4$ are positive and a prime $q>6t$ divides $(pt+1)/4$. In the enumeration $k\mid6$, $a\mid k$, $b=(k/a)q$, $e\mid a+b$, $e\equiv-1\pmod{4k}$. Write $L=(a+b)/e$. Then $1\le L\le k(1+q)/(4k-1)<q$.

* In the inverse orientation $pe\equiv-1\pmod q$, so $e\equiv t\pmod{4q}$. If $e>t$ then $e\ge4q+t$. For $a\ge2$, $a+b\le6+3q$ excludes this. Thus $a=1$, $k=6$ and $e=6q+1$, since a proper divisor is too small. This gives $t=2q+1$, impossible.
* In the direct orientation $p\equiv-e\pmod q$, so $et\equiv1\pmod q$ and $L\equiv at\pmod q$. Both numbers are positive below $q$, hence $L=at$. Then $a\mid b$ implies $a^2\mid kq$, forcing $a=1$ by squarefreeness. Now $et=1+kq$ is impossible modulo 4 since $et\equiv1$ and $4\nmid kq$.

Thus exactly the inverse entries with $e=t$ remain. Conversely $t\mid a+b$ and $t\equiv-1\pmod{4k}$ produce this entry since $pt\equiv-1\pmod q$. In particular $4kq\mid pt+1$ by coprimality and $4k\mid24$. When $a=1$, $v=kq$ satisfies $t\mid v+1$, giving the third [unit row](../../ESC/One.lean). Even without primality of $p$, put $u=(v+1)/t$ and $r=(1+(pt+1)/v)/t$. The latter is integral since $v\equiv-1\pmod t$. Then $r\equiv3\pmod4$ and $p+u+r=urt$.

An independent enumeration over all primes $19\le q<2000$ and positive $t\equiv3\pmod4$ with $6t<q$ checked 11,465 pairs using $p\equiv-t^{-1}\pmod q$. It found 1,051 matching inverse entries counting multiplicity, all with $e=t$, and no direct entries. The corollary restricts what this particular enumeration can add at a large factor. It does not force a matching entry.
