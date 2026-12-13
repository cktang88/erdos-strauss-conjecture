# Review of the large-prime offset bounds

I checked [GWindow.lean](../../ESC/GWindow.lean) at SHA-256 prefix `039ba9aee770` and the [Unitary.lean](../../ESC/Unitary.lean) refactor at `5de28fbda672`. **Both pass.** Independent Lean runs checked all eight public GWindow theorems, `ordered_root` and `ordered` with only subsets of `propext`, `Classical.choice` and `Quot.sound`. The sharper bound below is a separate paper deduction.

## Hypotheses and witness

At an external entry, [the orientation result](../LargeGLean.md) fixes $e=t$. Since $4k\mid24$ and $p\equiv1\pmod{24}$, we get $4k\mid pt+1$. The additional prime $q$ exceeds $t+1\ge4k$, so $4kq\mid pt+1$. The primality of $q$ is needed in this translation. The subsequent local `Row` definition is deliberately more general.

Set $v=(k/a)q$, $u=(a+v)/t$. A row gives $pt+1=4dav$ and $tu=a+v$. The positive denominators $dau,duv,pdav$ give a solution by $4duav=p(a+v)+u$. Neither coprimality of $a,v$ nor the residual exclusions are required for this identity. In `ordered_root` the exclusions remove $a=1$ and the diagonal, and give the lower bound 19 on the fixed offset when it is shorter. The old `ordered` theorem restores the primitive hypothesis to construct `HitAt`. There is no assertion that every ordered pair is primitive.

With `Core` and failure of `First`, we have $st=4da^2+1$ and $s>t$. Also $t(p+s)=4da(a+v)$, so $4da\mid p+s$. For $t\ge19$ we have $t>a$, whence $s=(4da^2+1)/t<4da$. Thus both offsets are least positive inverse residues with quotient $a\mid da$. The product bound $2da<p$ comes from `Root`. The congruence $t\equiv-1\pmod{4a}$ implies $s\equiv-1\pmod{4a}$, hence $s\ge t+4a$.

## Quantitative checks and sharpening

The identity
$$ap=sv-u=(st-1)u-as$$
follows by eliminating $4d$. Since $v\ge q>6t$, we have $u\ge7$ and $u=(a+v)/t<v$. Thus $ap>v(s-1)\ge q(t+4a-1)$. Using $a\le6$ gives $p>t(t+23)$ since $6(t-1)\ge a(t-1)$.

One can strengthen this on paper to
$$\boxed{6p>7t^2+330t-295}.$$
Indeed $ap\ge s(7t-a)-7$. For even $a$, both $st-1$ and $t^2-1$ are divisible by $8a$, the latter because $4a\mid t+1$ and $t-1$ is even. Since $t$ is a unit modulo $8a$, this gives $s\ge t+8a$. Consequently
$$p\ge (7t^2-7)/a+55t-8a\ge(7t^2+330t-295)/6.$$
Equality would give $p\equiv2t^2\pmod5$, impossible in the six Mordell classes. The only odd $a$ left by `Row.five` is 3. Then $12\mid t+1$ forces $t\ge23$, and $s\ge t+12$ gives $6p\ge14t^2+162t-86$. Its excess over the target is $7t^2-168t+209>0$ for $t\ge23$.

## Boundary tests

At $p=12289$, take $(t,k,a,q,d,s,u)=(119,2,2,1069,171,23,9)$. The row tests pass and $q>6t$, but $t(t+23)>p$. The fixed offset 23 is shorter and supplies `First` since $171$ has negative character at $p$, $23\cdot119=4\cdot171\cdot4+1$ and $p+23=4\cdot171\cdot2\cdot9$. This excludes applying the bound on size and row conditions alone.

As another check I enumerated the five $(k,a)$, $19\le t<300$ with $4k\mid t+1$, and $7\le u<60$. I kept integral primes $q=(tu-a)/(k/a)>6t$, took $t<s<t+600$ with $s\equiv3\pmod4$, and required integral $d=(st-1)/(4a^2)$ and prime $p=(4dkq-1)/t$ in a Mordell class. All 378 tuples satisfied the direct inverse conditions, both window inequalities and the sharper estimate. This checks algebra under the stated ordering. It gives no evidence of a prime satisfying all the `Core` conditions.
