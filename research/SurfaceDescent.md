# The cofactor 7 exception has unbounded integral points

[Lean](../ESC/SurfaceDescent.lean) · [Checks](../scripts/surface_descent.py) · [Source of the exception](reviews/RootLimit.md)

For $m=7$ and $p\equiv4\bmod7$, the exceptional product in [RootLimit](RootLimit.md) cannot be bounded by its polynomial identities and lift conditions alone. The new Lean theorem `exceptional` constructs arbitrarily large **integers** $L$ with
$$
4h-1=7L,\quad (7,L)=1,\quad r,s\mid h^2,\quad rs=44h^2,\quad L\mid r+s,\quad
4r\equiv4s\equiv3\bmod7.
$$
Thus $(-4r)^2\equiv(-4s)^2\equiv-44\bmod L$. Either congruence $p\equiv-4r,-4s\bmod L$ gives a dual witness at this index. If $L$ is prime and divides $p^2+44$, the two orientations cover all roots. For prime $p\equiv1\bmod12$ this yields a short Type II hit via `Lift.prime`. **Primality of $L$ remains open for the family.** Composite $L$ may have mixed roots.

## Checked orbit

In the [review's variables](reviews/RootLimit.md), write $A^2+11B^2=kL$ and $7L+1=88HAB$. Multiplication by $7k$ and completing the square give
$$
(7A-44CB)^2-(1936C^2-539)B^2=-7k,\qquad C=kH.
$$
Take $H=6,k=1$. The point conditions are $A\le B$, $A\equiv5,B\equiv1\bmod7$ and
$$
7(A^2+11B^2)+1=528AB.
$$
The Vieta replacement of $A$ would be $528B/7-A$, which is nonintegral. Instead choose $U>1,V>0$ with $U^2-69157V^2=1$, $(U,V)\equiv(1,0)\bmod7$. Multiply $264B-7A+B\sqrt{69157}$ by $U+V\sqrt{69157}$. This gives
$$
A'=UA+V(77B-264A),\qquad B'=UB+V(264B-7A).
$$
The conic and $A\le B$ imply $264A\le77B$, so $A'\le B'$ and $B'>B$. The seed and the unit are explicit numerals checked in Lean. Induction gives unbounded $B$. Put
$$
L=A^2+11B^2,\quad h=132AB,\quad r=264A^2,\quad s=2904B^2.
$$
Here $h^2/r=66B^2$, $h^2/s=6A^2$, $r+s=264L$ and $L\equiv1\bmod7$. All five public theorems passed the standard axiom audit.

## Does the Pell formula itself factor?

On paper there is **no polynomial factorization of $L$ on the rational conic**, even after passing to a fixed arithmetic subsequence of the Pell parameter in the following precise sense.

Setting $L=0$ gives $AB=1/528$ and $\theta=1/A$ satisfies $\theta^4+528^2/11=0$, Eisenstein at 11. Thus $L$ generates a prime ideal in the rational coordinate ring. Put $K=\mathbb Q(\sqrt{69157})$. The quartic field $\mathbb Q(\theta)$ contains $\sqrt{-11}$ but cannot contain $K$. Otherwise it would equal the compositum of these two quadratic fields, whose ramification index at 11 is at most 2 since their ratio adjoins the square root of an 11-adic unit. The quartic is totally ramified there. Consequently $[K(\theta):K]=4$, and the absolute ramification index at 11 in $K(\theta)$ is 4, since adjoining $\sqrt{69157}$ to the quartic likewise only requires a square root of a unit.

Use $z=264B-7A+B\sqrt{69157}$ as a multiplicative coordinate over $K$. The other factor is $-7/z$, so $A,B$ are linear combinations of $z$ and $1/z$. At $L=0$, with $v(11)=1$, we have $v(A)=-1/4$, $v(B)=-3/4$. Both $264B-7A$ and $B\sqrt{69157}$ have valuation $-1/4$. Their sum and difference multiply to $-7$, hence $v(z)=\pm1/4$. For any positive integer $j$ and 11-adic unit $\gamma\in K$ (including the seed times any power of the unit), substitute $z=\gamma t^j$. A root $t$ of $L=0$ recovers $\theta$ and has valuation $\pm1/(4j)$, forcing extension degree at least $j$ over $K(\theta)$. Thus $t^{2j}L(\gamma t^j)$, of degree at most $4j$, is irreducible over $K$. This does not exclude arithmetic compositeness of the integer terms.

## Numerical controls and scope

Run `python3 scripts/surface_descent.py` with SymPy. The first two $L$ are coprime. The seed $L$ has coprime factors $2972033$ and $L/2972033$. Assigning opposite signs on the two parts gives a root of $-44$ modulo $L$ in neither prescribed class, even retaining $p\equiv4\bmod7$. The script checks this residue without asserting it is prime. The search uses convergents of $\sqrt{1936C^2-539}$ for $3\le C<18000$, $7\nmid C$, at most 1,350 terms each and at most 1,800 bits in the denominator. It tests both signs and keeps the ratio, sign and coprimality conditions. All 358 retained candidates fail the base-2 Fermat test. This search does not bound $C$, and the orbit does not produce a label dividing the norm at a prescribed input.

The [Cayley cubic count](https://arxiv.org/abs/2611.14226v1) averages over rational points of bounded height. The [Markoff-like surface result](https://arxiv.org/abs/2509.02187v3) concerns finite-field orbits. Neither supplies a descent preserving a specified integral input. I checked the [Pasky campaign](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/STATUS.md), [Adeel Lean project](https://github.com/Adeel-19U/erdos-straus-lean/commit/b6dec06efb), [Tne-max notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and [OpenAI December release](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The proofs here use local imports.
