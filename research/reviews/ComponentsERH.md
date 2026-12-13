# Review of the two GRH selections

**Pass.** I checked [the application](../ComponentsERH.md) at SHA-256 prefix 1dc84ace7f75 against [Lamzouri, Li and Soundararajan](https://arxiv.org/html/1309.3595v3#S2.Thmlemma1) and the three local copies of the cited upstream Lean interfaces. This is a paper review. Dirichlet GRH, including the zeta case, remains an explicit input to the prime counts. I did not recompile the external formalization.

## Hypotheses and error terms

* The statement for primitive characters includes modulus one. The fixed-field prime band has eventual quantifiers after fixing the band and field. The weighted excess statement requires the additional off-line nonzero residue. Neither yields the needed uniform estimate by itself.
* The primitive nonprincipal conductor is at least 3. The second difference of the explicit formula in Lemma 2.2 cancels the entire possibly complex coefficient of $\log x$. The even quadratic term leaves $-(\log 2)^2$ and the convergent negative-power sums are bounded. The other errors are $O(\sqrt Y |\Re B(\chi)|)$. In Lemma 2.3 at 100 the real denominator is at least $1-2/10+1/100=0.81$ and the finite sum and parity errors are absolutely bounded. Lemma 2.1 for the inducing principal character gives $4Y-4Y+Y=Y$ as main term.
* For $\ell\mid M$, at most three powers of $\ell$ lie in $[Y,4Y]$. Their total weight is at most $3\log 2\log\ell$. The full loss is $O(\log M)$. There are at most $2\sqrt Y$ possible prime bases for higher powers, with the same three-power bound per base. After weighting, $O(\sqrt Y\log Y)$ suffices. The character expansion has coefficient absolute sum at most one before or after identifying equal characters. At $X=B\log^2 p$ the main term is at least $X/16$ against $O(\sqrt B\log^2 p)$, so a sufficiently large fixed $B$ suffices. At any fixed positive power $S$ of $p$ the principal contribution $\gg S/A$ dominates both errors.
* For the initial sign coset, $E$ is odd and divides no $n_i$ because of the coprimality with each $U_i$. All the positive-numerator Kronecker characters are even on units. Replacing $E$ by $-E$ can therefore enforce the class modulo four. The second coset uses CRT modulo $4D$ and $q$, which are coprime. The sign count only uses upper bounds on the indices of kernels. Independence is unnecessary.
* Since $q,s$ avoid $2DE$, the two square-root equations for each individual $h_i$ have invertible coefficient $E$. For sufficiently large $p$, $q<s<p$, so the three consecutive lifts are distinct modulo $p$. Also $(s/q)=(-p/q)=1$, whence $(q/s)=-1$ and $(W/s)=1$. Both prescribed residue classes are squares. The construction does not require a single index working for both initial roots.
* In the exceptional-row count the large-$v$ case gives $t=O(p/\sqrt S)$, and restricting it to one class modulo $A$ gives $O(1+p/(A\sqrt S))$ choices. The relation $r\mid C_t^2$ follows from reducing $(tW)^2=(r+C_t)^2$ modulo $r$. It needs no cancellation. Once $t,r$ are fixed, $s$ is determined. The claimed fraction follows in the specified range.

## A stronger obstruction for the whole denominator

Retain the construction of $q$ but now put $S=p^{3/5+\epsilon}$, $0<\epsilon<2/5$. The same conditional selection gives $\gg S/(A\log S)$ prime offsets $s$. Among these, the fraction with **any completion at all** at $x=(p+s)/4$ is at most $p^{-\epsilon+o(1)}$. This permits all divisors of $x^2$ and imposes no reservation of the prime $q$.

Indeed [Elsholtz–Tao, Proposition 1.7](https://arxiv.org/html/1107.1010v6#S1.SS7) gives $f(p)\ll p^{3/5+O(1/\log\log p)}$ for the total number of solutions at $p$. Distinct offsets give distinct denominators and each solution has at most three of them. Divide by the above prime count, using $A\ll\log^2 p$. In the original band $S=p^{2/3+\epsilon}$ this gives $p^{-1/15-\epsilon+o(1)}$ for the larger set of successful rows. The note's elementary estimate for the smaller set can be sharper at large $\epsilon$.

One can also see the $3/5$ threshold directly in the project's coordinates. By [completion](../../ESC/Completion.lean), a hit has $R\mid x^2$ and $s\mid x+R$ or $s\mid4R+1$. In the first case, complementation preserves the first congruence and gives $R\le x$. With $x+R=hs$ one has $h\le p/S$ and $(4h-1)x=ph+R$. Hence $R\mid (ph)^2$, leaving at most $p^{o(1)}$ choices for each $h$. In the second case write $R=a^2d$, $x=uad$ by reducing $R/x=a/u$, then write $st=4R+1$. By [small_coordinate](../../ESC/Remaining.lean), some member of $s,t,ud,ua$ is below $p^{3/5}$. The four alternatives cost at most $p^{3/5+o(1)}$ choices of $s$ in total.

* For fixed $s$ there is nothing else to count.
* For fixed $t$, $4tx=pt+4R+1$ gives $R\mid(pt+1)^2$ and determines $s$ from $R$.
* For fixed $ud$, split it in $p^{o(1)}$ ways and use $s\mid p^2+4du^2$, obtained by squaring $p\equiv4uad\bmod s$.
* For fixed $ua$, split it likewise and use $s\mid pa+u$ from $ust=a(s+p)+u$.

The small-coordinate argument here needs no Type II exclusion. The upper estimates are unconditional. Only the simultaneous prime supply uses GRH. This obstruction concerns density and permits exceptional successful offsets, so it does not decide existence.
