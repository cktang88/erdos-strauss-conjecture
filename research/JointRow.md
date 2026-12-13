# A direct miss can force a reflected mark on the same row

[JointRow.lean](../ESC/JointRow.lean) proves a sufficient criterion using a single repeated factor. The two required positions are separated by $4W$ multiplicatively. A valuation giving roughly a quarter of a cycle can suffice when that separation is known. Full coverage by a single ratio set would require roughly half a cycle.

## Checked rule

Let $p+s=4qW$, $a^h\mid W$, and work modulo $s$. Suppose
$$
a^d=1,\qquad -q=a^b\quad(0\le b<d),\qquad 4W=a^t,
\qquad t\le2h+1,\quad d-t\le2h+1.
$$
The exponent $d$ need not be the exact order. Define a window at $z$ to mean $s\mid z+a^i$ or $s\mid1+za^i$ for some $0\le i\le h$. Theorem `windows` forces the window at $q$ or at $p$. Indeed $-p=a^{b+t}$. If the window at $q$ misses, $h<b<d-h$. The gap bounds give $d-h\le b+t\le d+h$, proving the window at $p$. The proof allows composite moduli.

Both windows give [Rav's divisor pair](../ESC/Mordell.lean) at the very same $X=qW$, by `force`. The only powers used divide the actual cofactor. For a prime $p$ and $0<s<p$, the identity also gives $\gcd(s,W)=1$. For $r=W/a^i$ in the first orientation and $r=Wa^i$ in the second, the windows give the following marks.

| Window | Mark with $r\mid W^2$ |
|---|---|
| Direct at $q$ | $s\mid4q^2r+p$ |
| Reflected at $p$ | $s\mid4qr+1$ |

Thus `rescue` turns absence of **all** direct two-copy marks at this row into a reflected mark retaining one copy. In the ratio set of the divisors of $W$, $r/W$ spans exactly those ratios. The direct test at exponent $e=1,2$ asks for $-q^{1-e}$ and the reflected one for $-(pq^{e-1})^{-1}$. Inversion gives the targets $-1,-q,-p,-pq$ respectively. The proof uses just $-q,-p$. As in [the one-copy calculation](SquareRow.md#removing-one-copy-on-paper), the reflected mark suffices for a solution but need not retain the selected prime square.

## Prime families and a control

On paper, take any prime $s\equiv3\pmod4$, $s>7$, put $d=(s-1)/2$, $h=\lceil(d-2)/4\rceil$ and $t=2h+1$. Choose a prime $a>7$ generating the square subgroup modulo $s$, using Dirichlet in a generating class. A prime $q$ with $J(q,p)=-1$ on a short row has $-q$ in this subgroup by [sign transfer](../ESC/Remaining.lean), so **no discrete logarithm of $-q$ is required** to apply the rule. It suffices that $a^h\mid W$ and $4W\equiv a^t\pmod s$. For exact order $d$ and fixed shift the two gap bounds are sharp for coverage of every $b$ on the cycle, assuming $0\le t<d$. A gap between centers longer than $2h+1$ leaves the position $h+1$ steps into that gap uncovered. This concerns only the two power windows.

These hypotheses have infinitely many prime realizations for each such $s$. Choose by Dirichlet a prime $q>7$ distinct from $a,s$ with $q\equiv-a^{h+1}\pmod s$. Impose the following conditions by CRT on $W$.
$$
W\equiv0\pmod{a^h},\quad 4W\equiv a^t\pmod s,\quad
qW\equiv(s+1)/4\pmod{210}.
$$
Then $p=4qW-s$ is 1 modulo 840, a unit modulo $s$, and congruent to $-s$ modulo $q$ and $a$. Its progression is reduced. Dirichlet supplies arbitrarily large primes $p$ and sign transfer gives $J(q,p)=-1$. Here $b=h+1<d-h$, so the direct power window always misses. This construction does not exclude direct marks from the other factors of $W$.

At $s=59$ the Lean theorem `example59` takes $q=14561$, $W=2187(1+59k)$, $a=3$, $d=29$, $h=7$, $t=14$, $b=8$. It proves the direct window miss and the reflected success for every $k\ge0$. The following stronger check at $k=0$ is outside Lean. Both $p=127379569\equiv289\pmod{840}$ and $q$ are prime. The set of divisor ratios of $W=3^7$ has exponents $[-7,7]$ in the order-29 subgroup. This excludes $-1$ and $-q=3^8$ and hence **every** direct mark on that row. Meanwhile $-p=3^{22}=3^{-7}$, giving $r=3^{14}$ with $4qr+1=59\cdot4721682143$. The divisors of $pqW$ occupy 25 of 58 unit classes, below [the strict density threshold](Saturation.md). To verify the count, in the basis $\pm3^j$ the positive intervals are $[0,7]$ and $[1,8]$, and the negative intervals are $[8,15]$ and $[22,29]$ with exponents reduced modulo 29.

## Limits and sources

The unbounded family controls the factorization of a cofactor by choosing the input. For a given prime no argument here supplies a row with the repeated factor and the required shift. The next useful relaxation is to replace $a^h$ by a product of factors whose divisor exponents contain a long interval with a controlled starting point. An arbitrary set of the same cardinality can leave both targets uncovered.

The targeted arXiv, OpenAlex and GitHub refresh included [Dahan's composite witnesses](https://arxiv.org/abs/2611.08717), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [Pasky's divisor growth notes](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Wang's subgroup-chain Lean proof](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/blob/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d/lean4/ErdosStraus/SubgroupChainSaturation.lean), [Adeel's Lean repository](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [the stretched-depth project](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c) and [the solver notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). The proof uses local imports. None of these external projects was used as a certification of the universal claim.
