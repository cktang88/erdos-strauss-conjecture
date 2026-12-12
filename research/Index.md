# Moving upper inverse lifts to a lower index

[Lean proofs](../ESC/Index.lean) · [Inverse criterion](../ESC/Inverse.lean) · [Limits on removing lifts](Normalized.md)

**The positive $t$-step can be skipped throughout $p/4<g<p/2$ when searching for existence.** Every such hit gives a direct divisor at $0<G<p/4$, preserving the inverse $t$. Conversely the resulting lower hits are precisely the ones with $t<2v$, where $v$ is the lower quotient. For the filtered search one also retains the bound $G/v\ge11$. This is an index change within the Type I search. It requires no Type II assumption.

## The two directions

Take $p\equiv1\pmod4$ and inverse data
$$
0<r,t<4g,\qquad 4g\mid r+p,\qquad rt=4gc+1.
$$
For $p/4<g<p/2$, necessarily $r=4g-p<2g$. Therefore $0<2c<t$, where positivity uses $r\equiv3\pmod4$. Suppose
$$a=c+kt,\qquad k>0,\qquad g=ad.$$
Put $v=t-c$ and $G=dv$. Then $t/2<v<t$, $pt+1=4gv$ and $(k+1)t=a+v$. Consequently
$$
[4G(k+1)-p]t=4Gv+1.
$$
The bracket $R$ is positive and $R<4G$ since $v<t$. Also $t<2v\le2G$ and $4G<p$ because $R+p=4G(k+1)$ with $k\ge1$. Now $(G,R,t,v)$ are inverse data and $v\mid G$. This proves the descent in `ESC.Inverse.descend_upper`.

Conversely start with data $(G,R,t,v)$ with $0<4G<p$, $G=dv$ and $t<2v$. Always $v<t$. Write $R+p=4G(k+1)$, so $k>0$. Set $c=t-v$, $a=c+kt$ and $g=da$. The same identity gives $4gv=pt+1$, whence $p<4g<2p$ using $v<t\le2v-1$. Then $r=4g-p$ satisfies $rt=4gc+1$. This is `ESC.Inverse.ascend_direct`. The formulas recover one another and $g/a=G/v$. Thus $G/v\ge11$ gives $11a\le g$ and $22c<g$ since $a>2c$.

At $p=12721$ the upper data are $(g,r,t,c)=(3887,2827,11,2)$ with $a=299=2+27\cdot11$, $d=13$. At this index $c\nmid g$ and $r>g/11$, so neither a direct divisor nor a permitted positive $r$-step works. The lower data are $(117,383,11,9)$ and $9\mid117$.

## Scope and checks

The argument preserves the actual second factor $t$ and changes the first from $r+4gk$ to $R$. Both obstructions in [Normalized](Normalized.md) have $4g<p$. In the $t$-step example at $p=6441481$, $g=169$, one has $r+p=9529\cdot4g$ and the key equation becomes $pt+1=4g(9529t-c)$, so the quotient replacing $v$ would exceed $t$. The descent also does not cover $a=c+kr$. For instance at $p=2494340809$, $g=M+5=623585207$ the divisor $7063=14+371\cdot19$ works by this latter step, while $14\nmid g$ and $t>g/11$.

For $g=M+i$, $p=4M+1$, compare the full inverse criterion at $g$ with the [two Type II tests](Remaining.md) at $i$. The table gives the first $i$ with any of the three successes. Other Type I tests can succeed earlier. For example at $7257721$ the fixed Type I test succeeds at $i=7$ with divisor 263.

| $p$ | First $i$ | Successful tests there |
|---:|---:|---|
| 12721 | 5 | Inverse and fixed Type II |
| 16267729 | 5 | Inverse and fixed Type II |
| 7257721 | 15 | Inverse and fixed Type II |
| 8803369 | 27 | Fixed Type II |
| 2494340809 | 5 | Inverse |

The table can be checked with SymPy. It does not address failure of both Type II rows throughout their complete range.

```python
from sympy import divisors, isprime

def first(p):
    assert isprime(p)
    for i in range(1, 28):
        g, r = p//4+i, 4*i-1
        t = pow(r, -1, 4*g)
        c = r*t//(4*g)
        inv = any(a == c or (c < a <= g//11 and 22*c < g and
                  ((a-c) % r == 0 or (a-c) % t == 0)) for a in divisors(g))
        dual = any((p+4*b) % r == 0 for b in divisors(i*i))
        fixed = any((g+b) % r == 0 for b in divisors(g*g))
        if inv or dual or fixed:
            return i, inv, dual, fixed

for p in (12721, 16267729, 7257721, 8803369, 2494340809):
    print(p, first(p))
```

I refreshed arXiv and GitHub on December 12, 2026 UTC, including [Dahan's parametrizations](https://arxiv.org/abs/2608.24035v2), [joint factorization work](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md), [the fixed-shift Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and [a finite search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). The result here uses [the Type I symmetry](Remaining.md) interchanging $a$ and $v$ and tracks the least inverse residues under this change.
