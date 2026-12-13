# Review of the prime-power crossing criterion

I recompiled [PivotPath.lean](../../ESC/PivotPath.lean) with SHA-256 prefix d6675eda0ca7. The five public theorems primitive, concentrate, bridge, single and buckets each report only propext, Classical.choice and Quot.sound. I checked the [argument and control](../PivotPath.md) at prefix 03df57079273.

## Forcing and its limits

The identity for $Pp$ comes from the integer pair $(i,r_i)$ generating an ideal containing $p$. It needs neither a prime $p$ nor $\gcd(i,p)=1$. The condition $q\nmid p$ matters for cancellation. For example at $p=q=3$, $x=y=1$, $i=v=3$, $P=1$ and both sides vanish, so the claim that one side is a unit would fail. When $q\nmid pP$, vanishing of $C(i,y)$ modulo $q$ forces $S(x,i)$ to be a unit. Consequently a zero pivot product through the middle forces the entire power on an outer side. For the single crossing both hypotheses involve the same two sides. Exactly one then takes the entire power. This conclusion would be stronger than justified for two unrelated crosses in bridge, where the other **outer** side is unconstrained.

The height step uses the strict inequality after dividing by the unit $P$ modulo $N$. Its proof explicitly extracts one of the given endpoints even though the public conclusion only says a match exists. Nonzero sides in the short-label obstruction require distinct indices and coprimality with $p$, as stipulated. Repeated labels cost nothing in the congruence but leave the endpoint test equivalent to a hit.

## Sharper parity check on paper

Let $p,x,y$ be odd and $P$ odd. For any dyadic edge from $(i,j,k)$ to $(u,v,l)$ between retained misses, both $S(x,i)$ and $S(y,v)$ are even. A unit on either side would force the full power on the other, hence an endpoint hit. Thus $i,v$ are odd and
$$
F_i\equiv F_x\equiv F_y\equiv F_v\pmod2,
$$
since $P$ odd means $r_x\equiv r_y\bmod2$. The quotient conditions force $F_j,F_u$ into the opposite parity. Hence $S(y,j),S(x,u)$ are odd whether their second indices are even or odd. In particular the entire graph of misses has only sources, sinks and isolated vertices. An edge between misses can never satisfy the extra divisibility in single, as $C(i,v)$ is odd. Moreover
$$
v_2(C(i,j)-k)+v_2(C(u,v)-l)\ge n.
$$
Indeed by retention each valuation is that of the corresponding minor, strictly below $n$. The odd sides just established leave only the two valuations in the cross. This last inequality supplies a further way to exclude an edge between misses using the sizes of the two errors. The parity argument requires both pivot indices odd.

## Arithmetic control

At 2521 I checked primality by trial division. Recomputing the signed entries by Euclidean division gives the displayed matrix. The two diagonal minors are 680 and 106. The forward and reverse crossed minors are 136 and 530, respectively. The crossed quotient sum is 856 in the forward direction. The first pair hits with quotient multiplier 47. The second has positive gap 4 and $16\nmid856$.

I also excluded determinant one separately. For $1\le a\le b$, $4dab=p(a+b)+1$ gives $d\le(2pa+1)/(4a^2)$, forcing $a\le p$. Enumerating positive $d$ up to this bound at every such $a$, I found no positive denominator $4ad-p$ dividing $pa+1$ with quotient at least $a$. These checks certify the example only. A construction of retained endpoints and a qualifying edge for every remaining input is open.
