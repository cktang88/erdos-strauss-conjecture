# Scaling any two denominators does not guarantee a smaller prime source

Start with a solution $(x,y,z)$ at any prime $q$. Multiply two denominators by the **same arbitrary positive integer** $t$, and choose the third denominator $X$ freely. Can this produce a solution at every larger prime $p$? Even the prime $p=39769$, congruent to 289 modulo 840, defeats this induction. **The only other prime source is $587017$.** This strengthens the obstruction with $t=1$ in [Lift](Lift.md).

## Finite test even without bounding the source prime

For each target triple $(X,Y,Z)$ and each $t\mid\gcd(Y,Z)$ write
$$
\frac{t(Y+Z)}{YZ}=\frac mb,\qquad (m,b)=1.
$$
Then $y=Y/t,z=Z/t$. A source at $q$ requires $D=4b-qm>0$ and $x=qb/D$ integral. Since $\gcd(D,b)\mid q$ and $D/\gcd(D,b)\mid q$, necessarily $D\mid q^2$. For prime $q$ the only candidates are
$$
q=(4b-1)/m,\qquad q=4b/(m+1),\qquad q=(\sqrt{m^2+16b}-m)/2.
$$
Retain exact integral values with $q$ prime and check $D\mid qb$. This also suffices by substitution.

The [integer enumeration](../scripts/scale_source.py) is outside Lean. Sorted target triples have smallest denominator $A$ with $p/4<A\le3p/4$. For the other two use all factor pairs of $(pA)^2$ in
$$
((4A-p)B-pA)((4A-p)C-pA)=(pA)^2.
$$
Both factors are positive, since each of $1/B,1/C$ is smaller than their sum. Permuting every triple and keeping $Y\le Z$ covers every choice of the scaled pair. There are 61 triples, 2783 choices including the scale and 2480 distinct reduced fractions. The only source at another prime gives
$$
(q,x,y,z,t,X)=(587017,46433362276197,147186,50029402,245,9945).
$$

## Both restrictions matter

The target $(9945,36189790,5537037870)$ comes from the composite input $51$ with $(x,y,z)=(153,14,2142)$ and $t=2584985$. It also comes from the smaller prime $1223$ with $(x,y,z)=(374238,308,47124)$ and rational scale $2584985/22$. More generally, if $Y:Z=a:b$ in lowest terms, take any prime $q\equiv-1\bmod4ab$ and $H=(a+b)(q+1)/(4ab)$. The source $(q(q+1)/4,Ha,Hb)$ has that ratio. Dirichlet gives arbitrarily large such primes. The challenge for rational scaling is to descend.
