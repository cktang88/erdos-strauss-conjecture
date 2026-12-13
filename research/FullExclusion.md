# Reflected rows and unrestricted dual factors

[Lean](../ESC/FullExclusion.lean) · [Separator](NeutralSpan.md) · [Original projection](ProjectiveTensor.md)

Let $p=4M+1$ be prime, $3\mid M$. The binary span can use additional square classes without assigning a sign to each cell. The notation $\chi(a)$ means the Jacobi symbol at $p$.

## Projecting every dual test

For arbitrary $d,i>0$, take **any divisor**
$$
z\mid p+4di^2,\qquad z\equiv\pm1\pmod{4di}.
$$
Under failure of QuickII, $\chi(z)=1$. Indeed the negative congruence gives a [dual solution](GlobalII.md), including beyond the original index bound. The positive congruence gives $(d/z)=(i/z)=1$ by periodicity and $z\equiv1\bmod4$, so reciprocity gives $\chi(z)=(-4di^2/z)=1$. This is **positive**. In particular **first** permits all divisors of $p+4$ individually. They are all $1\bmod4$ under this exclusion, so $p+4$ has a primitive sum-of-two-squares representation by Gaussian factorization on paper. For general shifts, the congruence on $z$ still matters.

Given an ordinary projected cell with labels $a,b$ anywhere, **bridge** checks that $abz=Nu^2$ for a prescribed negative $N$ gives a solution under this exclusion. The positive congruence can occur at a proper factor even when the input shift $di^2$ is large.

## Reflecting the reciprocal array

Use new rows
$$
r\equiv1\bmod4,\qquad pr-1=4K,\qquad a,b\mid K,\quad a\equiv\pm b\bmod r.
$$
For every divisor $a$ of a positive $K$ the denominator $pr$ is $1\bmod4a$, so $(a/p)(a/r)=1$. The character at $r$ cannot see the sign of a residue, since $(-1/r)=1$. Hence **reflected** gives $\chi(a)=\chi(b)$ in either orientation, even at composite $r$, **without** assuming any exclusion. Coprimality to $p$ follows from $p\nmid K$. Thus $\nu(ab)$ is available as a positive column. On paper the same argument works when $p-r=4K>0$, using periodicity in the denominator directly.

At 8761 the reflected row $r=105$, $K=229976$ has labels $8,323$ since $323-8=3\cdot105$. Its column is $\nu(2\cdot17\cdot19)$. This violates the displayed separator in [NeutralSpan](NeutralSpan.md). Combining the ordinary reciprocal cell $(9,38)$ at 47 gives
$$
8\cdot323\cdot9\cdot38=17\cdot228^2.
$$
The test **example8761** verifies the inference to a solution. Here $9+38=47$, so the ordinary pair also solves the instance directly. The added relation is useful for generating the prescribed target 17. No universal claim follows.

## Next construction

A reflected partner of the least nonresidue $N$ can be generated from a divisor $r\equiv1\bmod4$ of $4dN^2\pm1$. Indeed for $K=dNb$ the equation $4dNb=pr-1$ forces $4dNb\equiv-1\bmod r$. Since $4dN$ is a unit there, $b\equiv\pm N\bmod r$ holds exactly when $r\mid4dN^2\pm1$ with matching signs. Require $pr\equiv1\bmod4dN$ for integrality. The problem is to cancel the resulting $b$ using ordinary cells or factors from the dual rows. Reflected rows alone cannot produce a negative class.

The December 13 scan checked [arXiv Erdős–Straus revisions](https://arxiv.org/abs/2611.14167v2), [least nonresidues](https://arxiv.org/abs/2405.13159v2), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/91ef9392639e68c097af2cf242dca29322aa7443), [Pasky](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a), [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1), [AI projects](https://github.com/search?q=erdos-straus+AI&type=repositories) and [notebooks](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). These were index and commit checks. No external theorem is used here.
