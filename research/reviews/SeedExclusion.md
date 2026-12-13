# Review of the oriented trial

**Pass after correction.** I checked [the paper argument](../SeedExclusion.md) at SHA-256 prefix 7178864bb058. At the earlier 16408ed56290 the proposed $v=2$ class was 3 modulo 4. For $p=1009,b=19$ the remainder of $p(b-1)+2$ modulo $8b$ is 76. The revised class 7 modulo 8 fixes the error.

## Arithmetic and character checks

Expanding $st=(4qW-p)(4qk-p)$ gives the claimed equation and the two linear factorizations. The character product is negative because $\chi(v)=1$ and $\chi(4q)=-1$. When $v$ is 2 or 3, reduction modulo $v$ shows $v\mid W$ iff $v\mid k$. If neither holds, [SmallComplement.small](../../ESC/SmallComplement.lean) applied at the original short offset implies $v\mid q$. This justifies using modulus $4kv$ in either orientation. If both hold, division by $v$ preserves both characters.

Both exclusions can **only fire at the positive coordinate**. If $4bv\mid p-1$, then $b\mid p-1$ and $\chi(b)=1$ by reciprocity on the odd part and $\chi(2)=1$. The other condition is exactly
$$
4bv\mid p(b-1)+v\quad\Longleftrightarrow\quad p-v=bc,\quad c\equiv p\pmod{4v}.
$$
Here $c$ is positive and $c\equiv1\bmod 4v$. Hence $\chi(c)=(p/c)=(v/c)=1$ and $\chi(b)=\chi(-v)=1$. Thus testing $k$ suffices. For $v=2$, $p-2\equiv7\bmod8$ and $b$ is odd, giving exactly the corrected class. For $v=3$, $c\equiv1\bmod12$ implies $b$ even and $bc\equiv b\bmod24$, giving the stated class in both directions.

The eight shifts use only $p\equiv1\bmod24$ and QuickII failure. In the [splitting argument](SplitPrime.md#what-joint-failure-would-require) the rows with $i=1$ for $d=1,2$ and their companions require no extra Mordell restriction here. For $p+3$, the fixed hit uses $X=(p+3)/4$, $r\mid X^2$ and $3\mid X+r$. The negative prime count allows the same prime in $t$ and $W$. Since $t\equiv-p\bmod4q$, none of its primes divide $q$.

## Independent checks

For every prime $p<15000$ in class 1 modulo 24, I tested every $b\mid p-v$ against the two corrected residue conditions. This gave 294 matches for $v=2$ and 274 for $v=3$, with exact agreement. I also enumerated $1\le k<\min(120,p)$ with $\chi(k)=1$, $(k,v)=1$, and every divisor $t\mid pk+v$ with $\chi(t)=-1$ and $4kv\mid p+t$. I verified the converse formulas, signs, norm identity, both coordinate congruences and strict shortness of the smaller offset in 1594, 561 and 285 cases respectively for $v=1,2,3$. These checks omit QuickII failure.

An actual oriented row illustrating the weaker class is $(p,q,v,W,k,s,t)=(169369,4834,2,11,43,43327,662079)$. Here $11\mid p-2$ but $k\equiv43\bmod88$. No divisor of $11p+2=37\cdot43\cdot1171$ is $-1\bmod88$. This tests the local calculation only. The prime has a fixed QuickII hit at $X=42343$ with divisor 23.
