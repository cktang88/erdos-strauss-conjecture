# Review of the orientation argument

**Pass.** I checked the [paper proof](../SeedCharacter.md) at SHA-256 prefix `332eb463cfe1`. The result is conditional on finding a base divisor and enough factors to change its residue. The new argument has no Lean certificate here.

## Hypotheses and proof

* The generalization retains the initial hypotheses on $p,q,s,N$, replacing the restriction on $v$ by $v>1$, $\gcd(v,pq)=1$ and $(v/p)=1$. In particular $0<s<p$ lets [SmallComplement.symbol](../../ESC/SmallComplement.lean) apply even for composite $q$. Every divisor of $N$ is coprime to $4qv$ since $p$ is. All six Mordell classes give $p\equiv1\pmod{24}$ and $p\equiv\pm1\pmod5$.
* Directly evaluating the symbols on classes $3\bmod4$ gives $11,19\bmod20$ at five and $19,23\bmod24$ at six. Multiplication by $9$ and $5$ respectively exchanges the two classes and is its own inverse. If $r$ divides both $s$ and $t$, division from $s$ still works. When $r=4q+1$ the norm test reduces to $p^2\equiv v\pmod r$ exactly.
* For general $v$, the Jacobi character on odd denominators factors through units modulo $4v$. The factor at two uses modulus eight only if $v$ is even. Positive numerator makes the character even by reciprocity. For $r_i\equiv1\pmod{4q}$ every odd prime dividing $q$ is a square modulo $r_i$ by reciprocity, and even $q$ forces $r_i\equiv1\pmod8$. Thus $(-q/r_i)=1$ and the norm gives $(v/r_i)=1$. Stripping the selected primes completely leaves $b$ coprime to the whole selected part of $N$. This makes the full product budget available, including powers initially on opposite sides.
* The moduli combine by $\operatorname{lcm}(4q,4v)=4qv$. The complement has the same residue since $-p$ is invertible. If the smaller factor $a$ were at least $p$, then $a-p\ge2$ and $a+p$ would be a positive multiple of $4qv$. The resulting contradiction leaves exactly the inputs for [NormReroute.solution](../../ESC/NormReroute.lean) with $D=qv$, since $D\mid K$ implies $D\mid K^2$.

## Independent controls

I used trial division for primality, modular powering for the signs and direct enumeration of $s=(-p\bmod 4q)+4qj$ in $(0,p)$ dividing $N$. Each row below has $q^{(p-1)/2}\equiv-1\pmod p$. The final column imposes $4qv\mid p+s$.

| $p$ | $q$ | $v$ | All short base divisors | Full class |
|---|---|---|---|---|
| 30241 | 22 | 5 | 2319, 4431 | 2319 |
| 171049 | 13 | 6 | 499, 26447 | 26447 |
| 1801 | 22 | 5 | 311 | none |
| 47881 | 13 | 7 | 5575, 7759 | none |
| 17183161 | 13 | 7 | 31, 1643, 87079 | 1643 |

With $W=(p+s)/(4q)$, the two original examples give initial values of $qW^2\bmod v$ are 2 and 1, respectively. At seven, $H=\{1,9,25\}\bmod28$. The last two rows test the distinction between group generation and coverage.

* For $p=47881$, $N=5^2\cdot53\cdot223\cdot7759$. The prime $53\equiv1\pmod{52}$ generates $H$ modulo 28, but occurs just once. Both base divisors are $3\bmod28$ and the target is $27\bmod28$. Neither works, even though the subgroup generated is full.
* For $p=17183161$, $N=5\cdot31\cdot53^2\cdot678145183$. Starting from $s=31\cdot53^2$, stripping both copies and restoring one yields $1643$. This tests a nontrivial reallocation with the full budget.

These failures concern one norm and one class. They impose no obstruction to solutions at other norms.
