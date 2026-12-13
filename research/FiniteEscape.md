# Escaping every fixed menu of rational denominator formulas

[Lean arithmetic](../ESC/FiniteEscape.lean) · [Example](../scripts/finite_escape.py) · [Earlier fixed searches](One.md)

**Conditional on [Schinzel's hypothesis H](https://doi.org/10.4064/aa-4-3-185-208).** Fix any finite list of rational functions $x_i(Z)\in\mathbb Q(Z)$, and any unit-square class $c^2\bmod D$ with $\gcd(c,D)=1$. Infinitely many **solvable** primes $p\equiv c^2\bmod D$ have no solution with any $x_i(p)$ as **any one** of the three denominators. The other two denominators are unrestricted. **Dickson's conjecture suffices** when all the polynomial entries split into linear factors over $\mathbb Q$, in particular for arbitrary affine formulas. Nonpolynomial rational functions need no prime-values conjecture.

The same primes can simultaneously avoid these further finite lists.

* For prescribed positive offsets $t(p)\equiv3\bmod4$ given by rational functions, no two divisors of $(pt(p)+1)/4$ sum to zero modulo $t(p)$. For this extension use H, or Dickson if each relevant $Zt(Z)+1$ splits. Fixed offsets use only linear forms. The fixed-denominator branch at $t(p)$ is already covered by $x(p)=(p+t(p))/4$.
* All three [Type II rows](TwoShift.md) at any prescribed finite index sets fail. Both linear sieve tests on $ap+u$ fail for any finite set of fixed positive pairs $(a,u)$. These additions use only linear forms.
* At each of any finitely many fixed positive $d$ there is **no** target divisor of $p^2+4du^2$ modulo $4du$ for **every** positive $u$ coprime to $p$, even if $4du\ge p$. This part uses a positive Jacobi sign, so does not address a test that first chooses a nonresidue depending on $p$.

The menu is chosen before the primes, with no uniform bound on the least escaping prime. It can depend on a fixed residue class. Taking the union of finitely many menus allows any input-dependent selection from that union. A test producing new parameters or factoring arbitrary inputs is outside this result. There is no implication from GRH to the prime-values hypothesis used here.

## A fixed character at a moving offset

By polynomial division a nonpolynomial rational function cannot be integral at arbitrarily large positive integers. Its polynomial part has bounded denominator and the nonzero remainder tends to zero. Also discard $x$ for which $4x(Z)-Z$ is eventually nonpositive, by [completion](../ESC/Completion.lean).

Take a sufficiently large odd prime $P\equiv c\bmod D$ by Dirichlet, and set $B=P^2$. Factor out the exact powers of the variable
$$
x(Z)=Z^k g(Z),\qquad 4x(Z)-Z=Z^j f(Z),\qquad g(0)f(0)\ne0.
$$
Avoid the finitely many primes in coefficient denominators and the nonzero constant numerators of these residual polynomials. Both $g(B),f(B)$ are positive. We will take $p\equiv B$ modulo all denominators. If $x(B)$ is nonintegral then so is $x(p)$, so skip it. Otherwise $h=g(B)$ and $T=f(B)$ are integers since their denominators are coprime to $P$. Both are units at $P$. Crucially
$$
T\equiv3\pmod4,\qquad T(P^j)^2+P^2=4P^{2k}h.
$$
Keeping the even exponent $2j$ handles arbitrarily high powers, including denominators divisible by the input.

The [seed lemma](../ESC/FiniteEscape.lean) gives $J(r,T)=1$ for every $r\mid h$. In general if $4h\mid Ta^2+b^2$ with $a,b$ odd, $T\equiv3\bmod4$ and $\gcd(b,h)=1$, then [sign_flip_modulus](../ESC/Remaining.lean) gives
$$
J(r,T)J(r,a)^2=J(r,b)^2=1.
$$
This includes even $r$ and composite $T$.

Arrange $p\equiv B\bmod T$ and
$$
x(p)=p^k h\prod_i Q_i,\qquad Q_i\text{ prime},\qquad Q_i\equiv1\pmod T .
$$
Then $T\mid4x(p)-p$ and every divisor of $p x(p)$ has character $+1$ modulo $T$, including products using repeated primes. The same holds for its square. A completion requires some divisor of $(p x(p))^2$ congruent to $-p x(p)$ modulo $4x(p)-p$, which would have character $-1$ modulo $T$. This contradiction is [exclude](../ESC/FiniteEscape.lean). It does not use coprimality of $p$ with the full moving offset.

For reciprocal offsets discard nonintegral specializations or wrong residues modulo 4 by including four times the denominators in the progression. Write $t(Z)=Z^j f(Z)$ similarly. Take $h=(Bt(B)+1)/4$, $T=f(B)$. Then $T(P^{j+1})^2+1=4h$. Normalize the irreducible factors of $(Zt(Z)+1)/4$ at $B$ in the same way. Every divisor has character $+1$ modulo $T$, so opposite divisors modulo $t(p)$ are impossible by `Positive.no_opposite`.

## Additional rows

For the fixed and dual Type II tests take $x=(p+4i-1)/4$ and $x=pi$, respectively. In the dual case $r\mid i^2$, $4i-1\mid p+4r$ would give $4i-1\mid pi+r$. Equivalently use the seed at $T=4i-1,h=i,a=b=1$ and $p\equiv P^2\bmod T$ to contradict $4i-1\mid pi+r$ directly. For the fixed row $x$ the relation is $4i-1\mid x+r$ with $r\mid x^2$, excluded by the same character argument for divisors of $x^2$.

For the third row normalize $4wZ+1$ for fixed $w>0$ so $4wp+1=(4wB+1)Q$ with $Q$ prime, $Q\equiv1\bmod4w$. If $4i-1$ divides this value with $w\mid i^2$, splitting off the prime yields a divisor $r\mid4wB+1$ congruent to $4i-1\bmod4w$. Thus $r=4j-1$ and $w\mid j^2$. All divisors of $j^2$ have character $+1$ modulo $r$ by the seed at $h=j,a=b=1$. This contradicts $4wP^2\equiv-1\bmod r$.

For fixed $a,u>0$ normalize $aZ+u$ at $B$ with $Q\equiv1\bmod4au$ and impose $p\equiv B\bmod4au$. A witness in either [sieve](../ESC/TypeII.lean) gives $r\mid aB+u$ with $r\equiv-1$ or $-B\bmod4au$. By the seed at $h=au$, $J(au,r)=1$. But $-au\equiv(aP)^2\bmod r$ and $r\equiv3\bmod4$, impossible.

Finally impose $p\equiv B\bmod 8d$ for every listed $d$. Since $P$ is coprime to $d$, $J(d,p)=J(d,B)=1$ by periodicity. [no_norm](../ESC/FiniteEscape.lean) excludes all the asserted norm targets. The same argument applies to any fixed rational polynomial $d(Z)$ taking positive integral values coprime to $p$. Write $d(Z)=A(Z)/b$ with integral coefficients and positive denominator. If $A(0)=0$ such values are impossible for $p>b$. Otherwise additionally impose $p\equiv B\bmod 8b|A(0)|$. Then $J(d(p),p)=J(bA(0),p)=1$ by reduction modulo $p$ and $p\equiv1\bmod4$.

## Simultaneous prime values and solvability

List once each distinct primitive irreducible integer factor $F$ with positive leading coefficient from all polynomials to normalize, removing the variable $Z$ itself. The list is fixed before choosing $P$. Take $P$ greater than $1+\sum_F\deg F$, avoiding also every $F(0)\ne0$. All $F(B)$ are positive units at $P$. Let $L$ be a common multiple of every prescribed modulus, including $8D$, all coefficient denominators times the moduli needed to preserve polynomial values, and $F(B)$ times every required modulus of a new factor. None contains $P$. Working with $p\equiv B\bmod L$ therefore makes
$$
Q_F=F(p)/F(B)
$$
integral and 1 modulo each required modulus. This uses full products even at shared primes. Evaluation of the factorization at $B$ proves the displayed product formulas with their exact multiplicities.

Choose $A>0$ avoiding the finitely many roots $F(-4A^2)=0$. By Dirichlet choose a large prime $R\equiv-1\bmod4A$ prime to $PL$ and every $F(-4A^2)$. Add $p\equiv-4A^2\bmod R$. This ensures a later dual hit at $i=(R+1)/4$ with $r=A^2\mid i^2$, hence a solution by the [Type II criterion](../ESC/Transfer.lean). Take the positive progression $p=p_*+LRn$ from CRT.

The polynomials $p,Q_F$ in $n$ have integer coefficients, positive leading coefficients and are irreducible over the rationals by invertible affine substitution. For any prime $\ell\ne P,R$ choose $p\equiv B\bmod L\ell$ by solving for $n$ modulo $\ell$ after dividing by $L$. Then $p$ is a unit and each quotient is 1 modulo $\ell$. At $R$ the extra class ensures nonvanishing. At $P$ the slope and all denominators are units and the degree sum is less than $P$. Thus no prime divides the product identically, which also ensures primitive coefficients. Hypothesis H now gives infinitely many simultaneous prime values. Only this step uses the conjecture. With linear factors alone it is Dickson's conjecture.

## Example and sources

Run `python3 scripts/finite_escape.py` with SymPy. At $P=11$, $p=203044896512761$, the formulas $(p-1)/2$, $p(3p+1)/4$, $(p^2+3)/4$ give $(h,T)=(60,119),(91,3),(3661,14523)$. The script verifies primality by multiplicative orders and checks the character obstruction. The middle offset is $3p^2$, so retaining the full offset in a coprimality argument would fail. This example checks the three denominators only.

[Adeel, CondFamilies.prop3](https://github.com/Adeel-19U/erdos-straus-lean/blob/b6dec06efb3d9dbc717c395482b2ac55ae369ae1/optimality/Optimality/CondFamilies.lean#L245-L320) conditionally eliminates fixed offsets. [HalfSieve](https://github.com/Adeel-19U/erdos-straus-lean/blob/b6dec06efb3d9dbc717c395482b2ac55ae369ae1/optimality/Optimality/HalfSieve.lean#L169-L240) uses positivity of the quarter factors. See also [Casafranca](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L153-L161), [Pyle](https://doi.org/10.5281/zenodo.24637806), [the local square argument](Character.md), [adaptive shifts](Adaptive.md) and [norm specialization](NormSwitch.md). The new ingredient here is a separate fixed character for each moving formula at the same large square specialization. The refresh also checked [Murakami](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c), [Pasky](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), a [sieve notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb), OpenAlex and arXiv. [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) remained first for the exact ASCII query. No external Lean proofs were imported.
