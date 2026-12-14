# Moving both CRT factors by a shear

**Paper result.** A determinant-two matrix keeps track of how the two signs in [MixedFrame](MixedFrame.md) were obtained. This gives an input-driven move that reaches zero remainder at $322030801$ from a failing seed and does the same at infinitely many primes. It also reveals why iterating these moves alone can fail regardless of the number of steps.

## The move

Fix $p>0$ and take any positive $a,b,L,h,r$ with
$$
k=(2ab-1)/h,\quad \ell=(2ab+1)/r,\quad
s=rk,\quad W=(p+s)/(4a),\quad d=Ls-b^2>0
$$
all integral. Thus $r\ell-kh=2$ and the matrix with rows $(r,h),(k,\ell)$ has determinant two. Set
$$
e=4a^2L-h\ell,\qquad K=eW-ad.
$$
Then $se=4a^2d+1$ and $4aK=pe+1$, so both $e$ and $K$ are positive.

Add $4a^2t$ times the second row to the first for integers $t\ge0$. Simultaneously replace
$$
 b'=b+2ak\ell t,\qquad L'=L+\ell^2t.
$$
The resulting matrix entries give $r'\ell=2ab'+1$ and $kh'=2ab'-1$. Consequently
$$
s'=s+4a^2k^2t,\quad W'=W+ak^2t,\quad e'=e,\quad d'=d+ek^2t.
$$
The last equality follows from $s'e=4a^2d'+1$. These moves preserve the mixed sign construction even without a zero remainder. Interchanging the two rows in the operation, add $4a^2t$ times the first to the second, change $b$ by $2arht$ and $L$ by $h^2t$, and replace $k^2$ by $r^2$ in the progression formulas.

## Choosing a step from the input

Since $se=4a^2d+1$, we have $(d,k)=1$. Choose $1\le A_0\le k^2$ with $A_0d\equiv W\bmod k^2$. For any nonnegative integer $j$ put $A=A_0+k^2j$. The exact test is
$$
 eA>a,\qquad W\ge Ad,\qquad
 t=\frac{W-Ad}{k^2(eA-a)}\in\mathbb Z .
$$
Indeed $W'-Ad'=W-Ad-k^2(eA-a)t$ is a signed difference. It is zero when the test passes and decreases strictly for each positive step when $eA>a$. Conversely $d'\mid W'$ forces $A=W'/d'\equiv A_0\bmod k^2$ and $eA-a=K/d'>0$. Thus this test captures every forward success on the shear. The least $j=0$ already gives an input-only trial. If $eA>a$ and $W\ge Ad$ but the trial fails, flooring $t$ leaves a positive remainder in the linear equation smaller than $k^2(eA-a)$.

For a [reproducible seed](../scripts/crt_shear.py) on $p\equiv1\bmod8$, choose $a=2,b=5,h=L=1,r=21$. Then $k=19,\ell=1,s=399,d=374,e=15$. At $p=322030801$,
$$
 W=40253900,\quad W\bmod d=280,\quad A_0=18,\quad eA_0-a=268.
$$
The first trial gives $t=416$. Now $r'=126485,h'=6657,b'=31621,L'=417,s'=2403215,d'=2253014$. [The direct formulas](MixedFrame.md#the-construction) yield
$$
(81108504,\ 10868539536,\ 388889388053138704).
$$
The parameters of the initial seed were found by a search, not a universal selection principle. With this fixed seed, the first trial still works for every
$$
p=53457+773984t,\qquad t\equiv416\bmod(840\cdot374),\qquad t\ge416.
$$
Indeed $W=18d+19^2\cdot268t$ gives the same $A_0$ and the same nonzero starting remainder. These $p$ are $1\bmod840$. The progression starts at the prime $322030801$ and its difference is coprime to that prime, so Dirichlet gives infinitely many primes.

## What the shear cannot change

At any admissible point, $d\mid W$ is equivalent to $d\mid K$, since $K=eW-ad$ and $(e,d)=1$. Both shears, arbitrary compositions and their domain-preserving inverses keep $e$ and $K$ fixed. Thus a long word still depends on the same pool of divisors of $K$.

For every prime $p\equiv1\bmod8$, **the entire slice $e=p-2$ fails**, even allowing changes of $a$ preserving $e$. Indeed a success would force
$$
 a d\mid(pe+1)/4=((p-1)/2)^2.
$$
Every prime divisor of the right side is a quadratic residue modulo $p$ by reciprocity and the sign of 2. Yet $d$ must be a nonresidue by [typeI_sign](../ESC/Remaining.lean), using $4d\mid p+s$ and $se=4a^2d+1$. This slice really has admissible starts. Take $a=1,s=e=p-2,d=(se-1)/4,b=2d,L=de,r=s,k=1,h=2b-1,\ell=e$. These satisfy all the starting identities.

To get past this obstruction one must also change $e$. For example, at fixed $s,a,b$ raising $L$ by one changes $e$ by $4a^2$ and $d$ by $s$. At fixed $a$, all attainable $e$ already satisfy $ep\equiv-1\bmod4a$. A way of choosing among these different slices so as to force an exact division remains open.

## Source check

The December 13 evening Chicago search included [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), the [fixed-denominator and norm paper](https://doi.org/10.5281/zenodo.24885065), [certificate spectra](https://doi.org/10.5281/zenodo.24885095), [a semiprime unit-fraction result](https://arxiv.org/abs/2606.15159v2), [Pasky's z107](https://github.com/pasky/erdos-straus/tree/89752005d0c30e3515dbe4e49887d30711f3cc20), [KokunoYumeto](https://github.com/KokunoYumeto/erdos-straus-workbench/tree/67eef9516c69c5c7f6b51ac237f8d4cf47028649), [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [CRT in Lean](https://github.com/ShubhamSharma2311/lean-chinese-remainder-theorem), [AI project listings](https://github.com/search?q=erdos-straus+AI&type=repositories) and [solver notebooks](https://github.com/Tne-max/erdos-straus-solver). These were revision, metadata and abstract checks. Problem 242 returned 403 and conventional search yielded a redirect or challenge. The derivation uses no new external claim.
