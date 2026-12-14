# A square forced by missing the two tests at three

[Lean proofs](../ESC/PairedNorm.lean) · [Where the two numbers come from](ScaledFrame.md) · [Finite tests](../scripts/scaled_frame.py)

**Checked implication.** Put $p=4M+1$ prime with $p\equiv1\bmod24$. If the first denominator $(p+3)/4$ fails and the [scaled construction](ScaledFrame.md) at $(L,t)=(3,2)$ fails, then there are integers
$$
0<i\le j,\qquad i+j=M,\qquad c^2=p+12ij.
$$
Moreover, every Type I common factor $d$ with $4d\mid p+s$ and $se=4a^2d+1$ has a negative prime divisor **outside** $12ij(i+j)$ for every such split.

## Why the square exists

The first miss implies that all divisors of $X=M+1$ are $1\bmod3$ by [Mordell](../ESC/Mordell.lean). The second implies the same of $K=3M+1$. Otherwise take $d\mid K$, $d\equiv2\bmod3$ and $b=a=1$. Then $s=(1+4d)/3$ and $W=(K/d+1)/3$ give the scaled solution. This is [ScaledFrame.first](../ESC/ScaledFrame.lean). Both $X$ and $K$ are odd.

For a prime $q\equiv1\bmod3$, take $z^2=-3\bmod q$. In the grid $0\le x,y\le\lfloor\sqrt q\rfloor$ two points have the same $x+zy\bmod q$. Their difference has norm $x^2+3y^2$ strictly between 0 and $4q$, divisible by $q$. It cannot be $2q$ modulo 3. If it is $3q$, divide $x$ by 3 and switch the coordinates to represent $q$. The norm is multiplicative, hence it represents both $X$ and $K$.

Write $X=x^2+3y^2,\ K=u^2+3v^2$. The difference $3X-K=2$ yields a signed matrix with all entries odd,
$$
r=3y-u,\quad \ell=3y+u,\quad k=v-x,\quad w=v+x,\qquad
r\ell-3kw=2,\qquad r^2+\ell^2+3(k^2+w^2)=3p+5.
$$
This gives the determinant in the [two-sign construction](Shear.md) before solving the last division. The sign, distribution of the factor 3, and divisibility conditions of a successful construction still matter.

Multiplication also gives
$$
c^2+3D^2=XK=3M^2+p .
$$
Take absolute values. Since $3(M+1)^2>XK$ and $p$ is nonsquare, $D<M$. Reduction modulo 4 gives $D$ even. Thus $i=(M-D)/2,\ j=(M+D)/2$ work. The Lean conclusions **Frame** and **Split** are separate existential statements. The proof does not require the output of one to be a particular representative of the other.

## The obstruction and a way to use it

By [typeI_sign](../ESC/Remaining.lean), $d$ has a prime factor $q$ with $(q/p)=-1$. The prime 2 is positive. For any odd prime dividing $12ij$, $p$ is a square modulo that prime because $c^2=p+12ij$. For primes dividing $i+j$ use $p=4(i+j)+1$. Reciprocity gives the exclusion **PairedNorm.outside**. Thus building $d$ entirely from factors of the two parts and their sum cannot work.

There is a stronger elementary observation on paper. The integral form
$$
F(u,v)=iu^2+cuv+3jv^2,\qquad
4iF(u,v)=(2iu+cv)^2-pv^2
$$
has discriminant $p$. Every negative prime dividing a value of $F$ divides both coordinates. Indeed it cannot divide $2i$, and the identity would otherwise make $p$ a square modulo that prime. This rules out even prime factors of **primitive** values as sources for $q$. For a difference of two primitive values this argument no longer applies. In particular, for a prime $q$ supplied by [PrimeSeed.supply](../ESC/PrimeSeed.lean) at $L=3$, every root $b$ of $-3p$ satisfies
$$
b^2+3c^2\equiv36ij\not\equiv0\bmod q .
$$
This puts the split and a guaranteed external prime in the same equation. It does not give the required divisor. Any proposed use must explain the integer lift and the sign congruence, since the displayed modular identity alone follows from the two inputs.

## An unsuccessful direct rule

At $p=67369$ the only unordered splits $(i,j,c)$ with positive $c$ are $(462,16380,9533)$ and $(7660,9182,29053)$. Try the indices
$$
h\in\{i,j,i/2,j/2,(c-1)/2,(c+1)/2,(i,j),(i,c\pm1),(j,c\pm1)\}
$$
where parentheses inside the set denote gcds. Both parts are even since if both were odd then $c^2\equiv5\bmod8$. Across the two splits there are 15 distinct indices. None gives a denominator $M+h$ or a divisor $r\mid h^2$ with $4h-1\mid p+4r$. The [enumeration](../scripts/scaled_frame.py) checks 37 triples and 97 different denominators. The same menu gives hits 6, 8 and 12 at $9601$.

Both primes have Type II hits at $h=5$. At $67369$ take $r=25$ in the dual test. At $9601$ take $65\mid2405^2$ and $19\mid2405+65$. This refutes the direct rule under the paired norm assumptions. The full residual case in **PairedNorm.conjecture_iff** also assumes QuickII failure and remains open.

## Trying to build the denominator before looking for its divisors

There is a direct way to use the square. Set $s=12ij-r^2>0$ for odd $r$. Then $p+s=c^2-r^2$, so $X=(p+s)/4=UV$ with $U+V=c$. The two factors come for free, and $r\equiv c\bmod 2q$ puts a chosen odd prime $q$ into $U=(c-r)/2$. At $9601$ this can give $i=4,j=2396,c=353$ and $X=7\cdot346=2422$. But at $67369$ **no denominator in any solution** even has $U+V=c$ for either split. For all 97 denominators the replay tests whether $c^2-4X$ is a nonnegative square. Direct divisor enumeration gives the same answer. Thus changing how the two known factors are used cannot rescue this particular restriction.

## Two different ways the new factors can fail

The common factor $d$ divides all three denominators in the Type I construction. For each input we therefore collected the negative primes dividing the gcd of some solution. This is a necessary test for using a proposed prime in $d$.

* At 67369 the negative prime factors of $c(c-1)(c+1)$ over **all** splits are $73,199,1709,9533$. None divides the gcd of any solution. In contrast the norm matrix from $x=80,y=59,u=122,v=109$ contains $v-x=29$, which divides all three terms of $(16936,3042564,29926276140936)$.
* At 695689 there are 88 triples and 222 distinct denominators. All three initial offsets and the scaled test at $(3,2)$ fail. The sole nonnegative norm choices are $x=416,y=17,u=10,v=417$. The possible absolute entries $|r|,|\ell|,|k|,|w|$ are $41,61,1,833$ up to swaps. None has a negative prime factor. Here the neighboring factors of $c$ do supply a negative prime, 13, dividing the gcd of a solution. QuickII succeeds with $h=18,r=81$.

Run `python3 -B scripts/scaled_frame.py --extended` for both controls. They test the indicated choices in isolation. A general argument needs to explain why some source works under the complete hypotheses.

The surviving primes in these two controls can actually serve as $d$, beyond the necessary gcd condition. Substitution in $4Aad=p+s$ and $4a^2d+1=se$ gives

| $p$ | $s$ | $d$ | $a$ | $A$ | $e$ |
|---:|---:|---:|---:|---:|---:|
| 67369 | 375 | 29 | 292 | 2 | 26375 |
| 695689 | 19 | 13 | 17 | 787 | 791 |

At 695689 both $c$'s are $-1\bmod13$. At 67369 the prime 29 occurs in the matrix. The table verifies compatibility after the fact. Neither construction has yet predicted the other three parameters from that prime.
