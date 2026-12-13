# Forcing a determinant from shared rows and columns

[Lean proof](../ESC/TensorHeight.lean) · [Remainder pair](RemainderPair.md) · [Earlier local tensor obstruction](ArithmeticTensor.md)

**Sufficient condition.** For any prime power $N=\ell^n$, a directed path of $n$ divisibilities between $n+1$ suitably close candidates forces a remainder match. Only the consecutive cross entries need to pass the divisibility test. At $N=8$ two edges need not force a hit among the listed candidates, even at a prime in the Mordell classes. A separate two-candidate test works with any positive integer modulus and an absolute product bound. The tests leave open the existence of suitable candidates under failure of QuickII.

## Shared labels

Write $r_i=p\bmod i$, $F_i=\lfloor p/i\rfloor$ for positive indices. Use the **signed** matrix
$$
C(a,b)=a(b-r_b)-r_a b.
$$
It has rank at most two over the rationals. The desired positive determinant $k$ may vary with the candidate $(a,b,k)$, subject to $4k\mid F_a+F_b+1$. A hit $C(a,b)=k$ suffices by [RemainderPair.solve](../ESC/RemainderPair.lean).

Fix a pivot $(x,y)$ with $P=C(x,y)$ a unit modulo $N$. Retain a candidate if
$$
 C(a,y)C(x,b)\equiv Pk\pmod N,\qquad |C(a,b)-k|<N.
$$
The first test reads only the two entries through the pivot. The second is an ordinary height bound on the signed gap, equivalently
$$
\left|1-\frac{r_b}{b}-\frac{r_a}{a}-\frac{k}{ab}\right|<\frac{N}{ab}.
$$
For rows and columns from possibly different candidates set
$$
H(a,b)=P C(a,b)-C(a,y)C(x,b).
$$
The same pivot is required throughout. [TensorHeight.factor](../ESC/TensorHeight.lean) checks
$$
H(a,b)=-(x r_a-a r_x)(y r_b-b r_y).
$$
In particular $H$ has rank at most one. On a retained candidate, $H(a,b)\equiv P(C(a,b)-k)\bmod N$, so $N\mid H(a,b)$ forces the desired equality.

## The directed path

For $N=\ell^n$, give the directed edge $i\to j$ when $N\mid H(a_i,b_j)$. On any list of retained candidates with **no exact hit**, each edge strictly decreases
$$
\nu_i=v_\ell(xr_{a_i}-a_i r_x)\in\{0,\ldots,n-1\}.
$$
Indeed, with $\mu_j=v_\ell(yr_{b_j}-b_jr_y)$ one has $\nu_i+\mu_j\ge n$ on an edge and $\nu_j+\mu_j<n$ on a miss at $j$. Neither factor can vanish at a miss. Thus every directed cycle or path of $n$ edges forces a hit. [TensorHeight.chain](../ESC/TensorHeight.lean) checks the path implication by induction with successive powers of the prime, listing the path in reverse. No primality or sign assumption on $p$ enters this implication.

As a corollary, a family of more than $n$ retained candidates with at least one cross divisibility in some direction between every two members forces a hit by pigeonhole. This last form is a paper corollary. A complete directed graph is much stronger than the path required in Lean.

## Two labels and the product bound

Take two candidates $(a,b,k),(u,v,l)$ satisfying the quotient and pivot congruences. If both crosses $H(a,v),H(u,b)$ are divisible by $N$, then
$$
H(a,b)H(u,v)=H(a,v)H(u,b)\equiv0\pmod{N^2}.
$$
For a prime power $N$, at least one diagonal is divisible by $N$, so the two separate height bounds suffice. For general $N$, reducing the identity modulo $N$ and cancelling $P^2$ yields
$$
N\mid(C(a,b)-k)(C(u,v)-l).
$$
Absolute product strictly below $N$ therefore forces a hit without separate height conditions. These are `force_power` and `force`. Different prime powers may choose different diagonals.

## Sharp controls on actual integer remainders

At $p=1129$ take $N=8$, $x=6,y=11$, $P=13$. The following data are on paper.

| $i$ | $a_i$ | $b_i$ | $k_i$ | $C(a_i,b_i)$ | $F_{a_i}+F_{b_i}+1$ | $x r_{a_i}-a_i r_x$ | $y r_{b_i}-b_i r_y$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 145 | 5281 | 2 | 6 | 8 | 539 | −24548 |
| 1 | 32 | 1571 | 1 | 5 | 36 | 22 | 1422 |
| 2 | 442 | 9 | 1 | 5 | 128 | 1028 | −19 |
| 3 | 26 | 1957 | 1 | 1 | 44 | 40 | −1280 |

The first three candidates satisfy both retained conditions and have the edges $2\to1\to0$. None is a match even with its actual positive determinant. Appending row 3 gives $3\to2\to1\to0$ and forces a match. Columns larger than $p$ are allowed in the exact problem.

The following two examples test the strict inequalities and the distinction between a prime power and a composite modulus with two different prime divisors. Use $p=1801$, targets $k=l=1$. The first row and column are the pivot.

| $N$ | Row indices | Column indices | Signed matrix in row order | Diagonal quotient sums after the pivot |
|---:|---|---|---|---|
| 15 | 134, 11, 459 | 59, 5, 23619 | $(271,241,1530091),(-164,4,51046),(-12164,-284,6)$ | 524, 4 |
| 8 | 75, 3, 247 | 76, 492, 2542 | $(1649,12033,53033),(-7,9,-319),(209,5825,3)$ | 604, 8 |

All seven entries outside the two candidate diagonals are 1 modulo the indicated modulus, so both crosses and both pivot tests hold. In the first example the errors $3,5$ are each below 15 and their product equals 15. In the second the errors $8,2$ attain the prime-power threshold. Both candidate diagonals miss in each example. All these finite patterns persist at infinitely many primes by taking $p$ in the same residue class modulo $840$ times the product of the indices and the positive determinants. This fixes every remainder and every relevant quotient congruence. Each indicated initial prime is coprime to that modulus. The controls do not assert failure of QuickII.

## Relation to OpenAI's arithmetic tensor theorem

The [December 11 theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269) concerns a product $Y$ of shared indices on a planar placement. For $Y=Z+G+L$ the approximation is dyadic with denominator depth $b$, the entries of $G$ are divisible by $2^q$, $q\ge1$, and $\log_2(1+3\|L\|_F/\|Y\|_F)+b/(b+q)<1$. Its conclusion bounds the loss of a spectral functional. The [Comparator scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24) excludes the general tensor bound.

Here the common indices are ordinary integer labels, and divisibility and archimedean error apply to explicitly shared entries. A rank-two matrix of signed determinants with off-diagonal constraints is not automatically a product of shared indices with that error decomposition. The argument above instead uses its exact minor identity. All seven public theorems replay with subsets of `propext`, `Classical.choice`, `Quot.sound`. No external theorem supplies the path.

The live comparison included [the merge](https://github.com/openai/math/pull/8), [Pasky's research](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Adeel's Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [the AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2).
