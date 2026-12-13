# One marked solution for two different inputs

[Lean](../ESC/Origins.lean) · [Referee report and prior art](reviews/Origins.md)

A Type II certificate at a target prime always comes from a **Type I solution at a strictly smaller nonsquare input**, with a specified orientation. The converse needs a congruence. This gives a way to test induction and identifies exactly what ordinary induction forgets.

## Canonical input

Start from any positive $a,b,d$ and put
$$q=4dab-1,\qquad g=\gcd(q,a+b),\qquad L=q/g,\qquad e=(a+b)/g.$$
Call $(L,g,a,b,d,e)$ a seed. Equivalently require positivity, $Lg+1=4dab$, $a+b=eg$ and $\gcd(L,e)=1$. Its output at $L$ is
$$
\frac4L=\frac1{dae}+\frac1{dbe}+\frac1{Ldab}.
$$
The input is canonical for this ordered triple $a,b,d$. Indeed, $q\mid z(a+b)$ holds precisely for multiples $z$ of $L$. Changing the ordered triple can change $L$.

The same data yield Type II at $p$ exactly when the chosen dual label hits,
$$
q\mid p+4da^2\ \Longleftrightarrow\ q\mid a+pb
\ \Longleftrightarrow\ p=1+gw,\quad L\mid e+wb
$$
for some integer $w\ge0$ and $p>0$. Then $\gcd(q,p-1)=g$ since $\gcd(L,e)=1$. This works even if $g$ and $L$ share primes. Merely checking independent residues modulo $g$ and $L$ can lose information.

Both the source reconstruction and the linear target equation appear separately in [Dahan's work](reviews/Origins.md). The extra structure here is the common normalization for **arbitrary** dual labels and the recovered gcd at the target. The proof keeps the same mark through the two evaluations. This follows the strategy of comparing different expressions for the same arithmetic object, discussed in the [OpenAI review](OpenAIReview.md). No external conjecture is needed.

## Why a nonsquare

The Jacobi symbol of $-4da^2$ at $q$ is $-1$ since $q\equiv3\bmod4$ and $d,a$ divide $(q+1)/4$. Modulo $g$ the same integer equals 1. Multiplicativity gives $(-4da^2/L)=-1$, also when $g,L$ are not coprime. Thus $L$ is odd and nonsquare. At a target the same proof gives $(p/L)=-1$.

## Exact remaining question

For a prime $p\equiv1\bmod12$, Lean proves that $4/p$ has the required decomposition if and only if at least one of the following holds.

* **Source**. There is a seed at $L=p$.
* **Incoming**. A seed with $Lg<p$ meets the target congruence at $p$.

The alternatives can overlap. To prove necessity we first select a short Type I or Type II witness. The former has $a+b=eg$ with $0<e<p$ and gives a source. For the latter the dual transfer yields some $q=4h-1<p$ and a divisor of $h^2$. Writing $h=abd$ and that divisor as $a^2d$ gives the ordered seed above. The inequality need not hold for every original representation. Restricting this disjunction to the six Mordell classes gives the full conjecture by `Origins.conjecture_iff`.

The induction hypothesis $\operatorname{Sol}(L)$ alone does not specify a source at $L$, much less the ordered factors and the residue required at $p$. Moreover coincident orientations give only an elementary case already covered by a prime factor of $p+1$, as the referee shows. The next question is to recover the required orientation from information at $p$.
