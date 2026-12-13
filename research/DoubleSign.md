# When the same negative primes disagree

Fix $p=4M+1$, $s=4j-1$ with $3<s<p$, and $X=M+j$. For $q\mid X$ the simple auxiliary test is $s\mid4q+1$. A direct test at modulus $q$ asks for $q+1=4dab$ with $q\mid a+pb$. These interact sharply. Even a long list of actual prime divisors having both required signs can miss every mark formed from that list. Another prime on the very same row can succeed.

## Checked in [DoubleSign.lean](../ESC/DoubleSign.lean)

* **paired** uses a prime $q\mid X$ and $s\mid4q+1$ to give $J(q,p)=J(q,s)=-1$, an actual [route](../ESC/Exchange.lean) with $(L,A,n,D,w,u)=(q,1,1,1,M,j)$ and a proof of $\operatorname{Sol}(p)$. Primality here gives $\gcd(q,M)=1$ since $j<q$.
* **overlap** proves that under $q\mid p+s$, $s\mid4q+1$, $q+1=4dab$, $a,b,d>0$, $s>3$ and $s\equiv3\bmod4$, the direct mark $q\mid a+pb$ holds **exactly** when $3s=4q+1$ and $b=3a$. No primality assumption. In particular if $q>s$ every orientation at $q$ fails. The small case is genuine, e.g. $(s,q,a,b,d)=(31,23,1,3,2)$.
* **progression** proves that for all $p=156955681+1074533880k$ with $k\ge0$, the primes 71 and 419 divide $X$ at $s=43$. Both have character $-1$ at both $s$ and $p$, and $J(s,p)=-1$ as well. Only 419 satisfies $43\mid4q+1$. Its route solves $p$. These integers are 1 modulo 840 and the progression has coprime initial term and step, so it includes infinitely many primes by Dirichlet on paper.

All four theorems, including the more general **exclusion** for $q>s$, have only the standard three Lean axioms.

## Arbitrarily many misleading prime powers at one row

The following extension is on paper. For every $n,h\ge1$ there is a row $s$ and a reduced residue class containing infinitely many primes $p\equiv1\bmod840$ with $J(s,p)=-1$, $\gcd(M,j)=1$, and $n+1$ prescribed distinct prime divisors of $X$. All are 3 modulo 4 and have character $-1$ at both $s$ and $p$. The first $n$ occur with exact multiplicity $h$. Writing $Q$ for their product,

1. no divisor of $Q^{2h}$ supplies an auxiliary target $LA$ at $s$, even allowing all choices of ordered factors,
2. no divisor of $Q^h$ greater than 1 is a direct modulus for $p$, and $s$ itself is no direct modulus,
3. even two divisors of $Q^{2h}$ cannot sum to 0 modulo $s$,
4. the last prime supplies the exact auxiliary mark at $s$.

**Direct transfer lemma.** Suppose $q>s^2$, $q\mid p+s$, $q+1=4dab$ and $q\mid a+pb$. Then $s\mid q+1$. Indeed $sb=a+kq$ for $0\le k<b$, using $a<q$ and $s<q$. If $k=0$ this gives the result. Otherwise
$$
a=k+b(s-4dak).
$$
As $0<k<b$ and $a>0$, the parenthesis is nonnegative, and it is positive since $s$ is odd. Hence $b<a<s$ and $4da<s$, contradicting $q+1=4dab$.

**Construction.** Choose by Dirichlet a prime $s\equiv43\bmod840$ so large that $(s-1)/2>2\sum_{e=1}^{2nh}e$. Thus $j=(s+1)/4$ is coprime to 210. Among the $(s-1)/2$ nonresidues choose $r$ avoiding $r^e=-1$ and $4r^e=-1$ for $1\le e\le2nh$. The root bound over the field ensures existence. Choose $n$ distinct primes $q_i>s^2$ congruent to $r\bmod s$ and to $3\bmod4$, and one more such large prime $q_*$ with residue $-1/4\bmod s$ instead. Again Dirichlet applies. The last residue has negative quadratic character since $s\equiv3\bmod4$.

Choose a nonresidue $c\bmod s$ avoiding $-4t$ for every $t\mid j^2$. This is possible since there are strictly fewer than $2j-1=(s-1)/2$ such divisors by pairing around $j$ and observing $j-1\nmid j^2$ for $j>2$. Require
$$
p\equiv1\bmod840,\quad p\equiv-1\bmod j,\quad p\equiv c\bmod s,\quad
p\equiv q_i^h-s\bmod q_i^{h+1},\quad p\equiv-s\bmod q_*.
$$
The moduli are pairwise coprime and the residues are units. CRT and Dirichlet give arbitrarily large primes in this class. These conditions ensure the claimed multiplicities and $\gcd(M,j)=1$. Reciprocity gives $J(s,p)=-1$. For every prescribed prime $q$ the identity [sign_flip_modulus](../ESC/Remaining.lean) applies since $4q\mid p+s$, giving both negative signs.

**Verification.** In a route at $s$ the factor $n'D$ divides both $M$ and $j$, hence is 1. Therefore the auxiliary target must satisfy $4LA\equiv-1\bmod s$. Every divisor of $Q^{2h}$ reduces to $r^e$ for $0\le e\le2nh$, so none works. The ratio of two such divisors or its inverse has the same form, excluding opposite residues. Every divisor $q>1$ of $Q^h$ divides $p+s$ and exceeds $s^2$, so the direct transfer lemma excludes all these moduli. At $s$ itself a direct mark would force $p\equiv-4da^2\bmod s$ by multiplying through by $4da$, with $dab=j$ and $da^2\mid j^2$. This contradicts the choice of $c$. Finally $q_*$ meets both hypotheses of **paired**.

This is a single-row obstruction with arbitrary size and multiplicity. It does not restrict the other factors of $X$, products exceeding the stated budgets, or other offsets. It supplies a reason to require an argument that selects the right residue using extra information about the input.

## Source comparison

The refresh included [Adeel's nonresidue formalization](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d2fe44b53c12ea873405bd09d04607cc163ca8a/optimality/Xi5/NonResWitness.lean), [Pasky's profile work](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md), [the GPU notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_colab_gpu_sieve.ipynb), [OpenAI/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) and [arXiv 2611.14167](https://arxiv.org/abs/2611.14167). The argument above uses the local [exchange](Exchange.md) and the [referee's sign observation](reviews/Exchange.md). No external code or claimed resolution is assumed.
