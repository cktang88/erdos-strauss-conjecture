# Independent review of large-prime G entries

I checked [LargeG.lean](../../ESC/LargeG.lean) at `cc23493459bc` and [LargeGLean.md](../LargeGLean.md) at `8d8570b6928f`. All six public theorems compiled with Lean 4.36.0 and had only the standard three axioms. No gap found. The [external enumeration](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Optimality/GTable.lean#L96-L105) matches the arithmetic conditions. The two upstream revisions cited in the note have identical blobs for GTable (`10874ae5`) and GGeneral (`7f7dfa1e`). In the local range the positive divisibility conditions force $k,a,e>0$. Since $q>a$ the divisor $e$ is a unit modulo $q$, so the inverse residue search has a unique answer and does not depend on its fallback value.

## Sharpness and a more precise interval

At the boundary $q=6t-1$, $q\mid pt+1$ implies $q\mid p+6$ and $e=q+6$ satisfies $24\mid e+1$ since $4\mid t+1$. For $q=17$, $p=1201$ and $t=3$ both congruences check. Dirichlet first supplies arbitrarily large $q\equiv17\pmod{24}$, all coprime to 840 and 6. For each one, CRT gives a reduced class $p\equiv1\pmod{840}$, $p\equiv-6\pmod q$. The second application of Dirichlet is for a fixed modulus, so no uniform prime bound is required. These examples establish sharpness of the ratio for excluding direct entries, without any simultaneous failure assumption.

Here is an additional deduction on paper. **For $q>3t$, a direct entry exists exactly when $L=6t-q$ is a positive divisor of $(t+1)/4$.** Indeed the quotient argument in the Lean proof works whenever $a t<q$, so $a\le3$ is excluded. This leaves only $a=k=6$. The quotient $(6+q)/e$ lies strictly between 0 and $q$ and is congruent to $6t$ modulo $q$. Since $6t<2q$ and $q\nmid6t$, the only remaining possibility is $L$. Hence $(e+1)L=6(t+1)$ and $24\mid e+1$, proving the claim in one direction. Conversely with such $L$, set $e=6(t+1)/L-1$. It is positive with $eL=q+6$ and $e\equiv-1\pmod{24}$. Since $L\equiv6t\pmod q$, we get $et\equiv1\pmod q$ and $q\mid p+e$. Consequently there are no direct entries in $3t<q<(23t-1)/4$ either.

The inverse equivalence holds already for $q>t$. The small case $e<4q$ is unchanged. If $e\ge4q$ then $a+(k/a)q\le6+6q<8q$ since $q\ge5$. The quotient is 1, so $a\equiv t\pmod q$. Now $0<a\le6<t+q$ and $t<q$, giving $a=t\ge3$ and thus $e=t+(k/a)q<3q$, a contradiction.

## Enumeration

I tested all 253,099 pairs with $5\le q<4000$ prime, $3\le t<q$ and $t\equiv3\pmod4$, using $p=-t^{-1}\bmod q$ and enumerating every divisor $e$ of each of the nine possible values $a+(k/a)q$ counted with multiplicity. The inverse characterization gave exactly the enumerated set on every pair, nonempty in 3,052 cases. For $q>3t$ the direct set agreed exactly with the claim above, nonempty in 162 cases. A nontrivial quotient example has $t=19$, $q=109$, $p\equiv86\pmod{109}$, $L=5$, $e=23$.
