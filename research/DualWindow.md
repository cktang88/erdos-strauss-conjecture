# A single Jacobi test for two different factorizations

[Lean](../ESC/DualWindow.lean) · [First observation at 31](InverseCenter.md) · [Classification](reviews/DualWindow.md) · [Second review](reviews/DualClassification.md)

For a prime $p>31$ with $p\equiv9\bmod40$ set
$$
H=(p+31)/40,\qquad T=(31p+1)/40.
$$
**both31** proves that the full direct test at 31 or the reciprocal opposite-pair test at 31 succeeds exactly when **some divisor of $HT$ is a quadratic nonresidue modulo $p$**. Either success gives a solution. One can equivalently test for a nonresidue prime factor modulo 31, by multiplicativity and [sign transfer](SharedLabel.md). The two tests separately have the same character criterion on $H$ and $T$ respectively.

The earlier six-class observation used only divisors of $10H$ in the direct test. The full direct test uses divisors of $10pH$. The extra factor removes the restriction on $p\bmod31$. For example at $67369$ one has $p\equiv6\bmod31$ and $H=5\cdot337$. The smaller set of divisors supplies no pair. But $25+p=31\cdot2174$ and $25,p$ both divide $10pH$. The [review](reviews/DualWindow.md#control) checked this example including the separate reciprocal solution at 23.

## Why the same test works

Take any $t\equiv3\bmod4$, with $4G$ dividing the relevant numerator. Given $q$ in its cofactor, write
$$
p+t=4Gqr\quad\text{or}\quad pt+1=4Gqr.
$$
Seek $xy\mid G$ with $t\mid qx+y$ or $t\mid x+4Gqy$. In the first case $qx,y$ work on either row. In the second, multiplication by $r$ gives
$$
r(x+4Gqy)=
\begin{cases}
rx+py+ty &\text{direct},\\
rx+y+pty &\text{reciprocal}.
\end{cases}
$$
Thus use $rx,py$ on the direct row, $rx,y$ on the reciprocal row. These are **direct** and **reciprocal** in Lean. This argument requires no primality or quadratic signs.

A cover requires all divisors of $G$ to have Jacobi sign $+1$ modulo $t$, and the above alternatives to work for **every** class $q$ of sign $-1$. Because $t$ is 3 modulo 4, opposite units have opposite signs. On the direct side the [prime factor theorem](../ESC/Character.lean) places a negative prime in the denominator. On both sides sign transfer keeps the negative factor out of $G$. This proves necessity. Sufficiency uses the construction above.

* **direct_iff** takes prime $p\equiv1\bmod8$, $0<t<p$ and $p+t=4GH$ with a cover.
* **reciprocal_iff** takes prime $p\equiv1\bmod4$, $t\equiv3\bmod4$ and $pt+1=4GT$ with a cover.
* **both** combines the two for a common $t,G$. No coprimality of $H,T$ is needed. **cover31** checks the fifteen negative residues for $G=10$.

## Why this does not scale by itself

Two different factorizations at the same $t,G$ imply $4G\mid t^2-1$. Yet full coverage requires $\varphi(t)\le4\tau(G^2)$ since ratios $x/y$ with $xy\mid G$ have at most $\tau(G^2)$ possible exponent vectors. The [classification and reproducible scan](reviews/DualWindow.md#why-the-scan-terminates) and [independent check](reviews/DualClassification.md) leave just eleven possible offsets and twenty pairs $(t,G)$. This part is outside Lean. Thus the common-cover version has no unbounded extension. The one-sided criteria and the two explicit congruences for an individual $q$ remain valid at unbounded offsets. The [cross-row test](ProjectiveTensor.md) offers a way to use partial information from several distinct offsets.
