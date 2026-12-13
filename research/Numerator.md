# A single divisor for a larger numerator

[Lean criterion](../ESC/Numerator.lean) · [Unrestricted rows](../ESC/FreeRow.lean) · [Row referee](reviews/FreeRow.md) · [Numerator referee](reviews/Numerator.md)

## The open implication

Take a prime $p=4M+1$ in the six Mordell classes. Suppose **QuickII** fails, meaning that neither of the [two complete Type II searches](Remaining.md) succeeds. The following equivalence is **Numerator.larger_iff** in Lean.

$$
\frac4p\ \text{has a three-term expansion}
\quad\Longleftrightarrow\quad
\exists q\ge11\ \text{prime},\quad J(q,p)=-1,\quad
\frac{4q}{p}\ \text{has a three-term expansion}.
$$

All terms are positive unit fractions. The reverse direction multiplies the three denominators by $q$. For the forward direction a solution forces **TightI** by the Type II exclusion. This supplies $s+p=4uad$, $sv=ap+u$ and $J(d,p)=-1$. Take a negative prime factor $q$ of $d=qb$, necessarily at least 11 in these classes. Put $W=uab$ and $D=bu^2$. Then $D\mid W^2$ and
$$
p^2+4qD+sp=4qbusv .
$$
The criterion below gives the claimed expansion. This direction starts with a solution. **Numerator.conjecture_iff** leaves the existence of a larger numerator at every such prime as the remaining obligation.

## The checked divisor criterion

For any prime $p$ and natural $A$ coprime to $p$, **Numerator.criterion** proves that a three-term expansion of $A/p$ exists exactly when some natural $W,s,D$ satisfy
$$
p+s=AW,\qquad D\mid W^2,\qquad s\mid p^2+AD .
$$
These equations force $s,W,D>0$. Neither a bound on $s$ nor coprimality of $s$ with $p$ is needed.

* **Read.** Write $W^2=DC$ and $B=pW$. Since $\gcd(A,s)=1$ and $A(B+D)=ps+p^2+AD$, we have $s\mid B+D$. Also $(p^2+AD)C=B+p^2C+sW$. The denominators are
$$
W,\qquad (B+D)/s,\qquad (B+p^2C)/s .
$$
* **Write.** Clearing denominators forces a term with denominator $W$ divisible by $p$. Write $AW-p=pt$. The other two denominators satisfy $tyz=W(y+z)$, so the positive factors $F=ty-W$ and $G=tz-W$ multiply to $W^2$. Swap them to arrange $p\mid G$. Now $D=pF\mid W^2$ and $pW+D=pty$, as required. This proves existence even with $p\mid W$. It makes no claim about every term of the original triple.

This formalizes the observation in the [row referee report](reviews/FreeRow.md) for arbitrary coprime numerators. The product identity is also used in the [independent denominator enumeration](LeastSupplier.md).

## Why the diagonal is different

**FreeRow.conjecture_iff** allows a prime $q$ with $J(q,p)\ne1$ and asks for the displayed test at $A=4q$. For $q\ne p$ it is precisely the larger-numerator problem. For $q=p$ we have $s=p(4W-1)$, and cancelling one $p$ gives
$$
D\mid W^2,\qquad 4W-1\mid p+4D.
$$
This is equivalent to **QuickII** on the stated classes by **FreeRow.diagonal**. The rational number $4p/p=4$ cannot be a sum of three positive unit fractions. Applying **Numerator.criterion** on the diagonal would violate its coprimality hypothesis. The more general **FreeRow.solve** handles both $s\mid p+4E$ and $s\mid p^2+4E$ when $p+s=4X$ and $E\mid X^2$, including $p\mid s$.

## What remains of the least-prime idea

The table gives finite controls outside Lean. For each $p$, the first two primes of negative character are $q_1,q_2$. The exact enumeration finds **no** expansion at $4q_1/p$, and the triple in the table works at $4q_2/p$. Each also admits a Type II witness $D\mid i^2$, $4i-1\mid p+4D$, $3i^2\le M$.

| $p$ | $q_1$ | $q_2$ | One triple at $4q_2/p$ | $(i,D)$ |
|---:|---:|---:|---|---|
| 120121 | 19 | 23 | 1306, 5115602, 470513957 | 6, 2 |
| 196081 | 11 | 13 | 3771, 67220132, 49704007539851532 | 12, 36 |
| 349801 | 23 | 29 | 3016, 19184399, 142402587896 | 6, 36 |
| 1672609 | 37 | 41 | 10199, 632246202, 921182716314 | 15, 25 |

To reproduce the table, run the following in the repository root.

~~~python
from scripts.least_supplier import prime, triples
for p, i, D in [(120121, 6, 2), (196081, 12, 36), (349801, 6, 36), (1672609, 15, 25)]:
    q, r, *_ = [t for t in range(2, 42) if prime(t) and pow(t, p//2, p) == p-1]
    assert not list(triples(p, 4*q))
    assert i*i % D == (p+4*D) % (4*i-1) == 0 and 3*i*i <= p//4
    print(p, q, r, next(triples(p, 4*r)), i, D)
~~~

The first prime alone fails without the Type II exclusion. These examples leave both the two-prime question and the weaker conditional implication open. At $p=3361$ the [referee's unique triple](reviews/Numerator.md) shows that even allowing arbitrary $s$ one cannot always take $D$ square for a fixed $q$. Instead absorb $\gcd(D,W^2/D)$ into the numerator and select a negative prime **after** finding the short divisor. This last prescription still needs an existence proof.
