# Independent review of the small reciprocal roots

December 12, 2026 Chicago. I rechecked [SmallRoot.lean](../../ESC/SmallRoot.lean) at SHA-256 prefix `5a5f2358a657` and the [paper analysis](../SmallRoot.md) at `562df1db3cd1`. All nine public theorems compiled independently with only `propext`, `Classical.choice` and `Quot.sound`. **No gap found.**

## Boundary cases and dependencies

The root congruence and the equation imply $4da(a+v)\equiv0\pmod t$. This forces $t\mid a+v$ even for composite $t$, since $4dav\equiv1$. When the unit family fails, no divisor of $dav$ has residue $-1$. Testing $av,d,da,dv$ gives the four exclusions in order. An independent enumeration of all 121 choices of $(a,d)$ modulo 11 leaves exactly $(2,2),(9,2),(4,6),(7,6)$. In every case a divisor of $dav$ has residue 4. The proof handles composite $d$ by extracting a negative prime before invoking the small-offset theorems. There is no premise that all prime factors have the same sign.

The converse uses $K=xy$ with $x\equiv4,y\equiv9\pmod{11}$. It allows $q$ to divide both factors. The four cases in the note all work. At $12721$ the choice $x=13^2,q=13$ consumes too many copies for $qx\mid K$ but $13+207=220$ and $13\cdot207\mid K$. At $534601$ the residue set of divisors of $K$ is exactly $\{1,2,3,6,7\}$, so the prime test alone fails to ensure an opposite pair. These examples certify local arithmetic only. The assertion about an ordered shorter root retains the extra hypothesis excluding `Leaves.First` because normalization may otherwise produce a shorter fixed offset.

## Additional paper consequence for every designated prime

Suppose $p\equiv1\pmod4$, $K=(11p+1)/4$, $K=xy=qm$, $x\equiv4\pmod{11}$ and the prime $q\equiv2$ or $6\pmod{11}$. **If $3\mid m$, each such choice of $q$ gives a nonzero [mixing score](../Mixing.md) at $(11,m)$.** The extra assumption is automatic for $p\equiv1\pmod{12}$, since then $3\mid K$ and $q\ne3$.

Indeed $K\equiv3$ and $y\equiv9$ modulo 11. The table gives $D\mid m^2$ with $D\equiv8$, exactly the residue needed for $11\mid4D+1$.

| Split | $q\equiv2$, $m\equiv7$ | $q\equiv6$, $m\equiv6$ |
|---|---|---|
| $x=qz$, $m=zy$ | $ym$ | $z$ |
| $y=qz$, $m=xz$ | $3z$ | $x(m/3)$ |

Each entry is a product of two divisors of $m$. For the lower row use $z\equiv9/2=10$ when $q\equiv2$ and $m/3\equiv2$ when $q\equiv6$. Thus [Mixing.target](../../ESC/Mixing.lean) supplies $uv\mid m$, $11\mid u+qv$ while retaining the specified $q$. The four-case table in `Pattern.opposite` could instead assign $q$ to the leftover factor.

Dropping $3\mid m$ fails for this stronger conclusion. At the prime $1601$, $K=4403=7\cdot17\cdot37$, $x=37$, $q=17$. The pattern works via $37+7=44$, while the divisors of $m^2=259^2$ have residues exactly $\{1,2,3,4,5,6,7,9\}$. The required 8 is absent. The check below found 4,584 eligible $(p,q)$ with $p\equiv1\pmod{12}$, all successful.

```python
from sympy import divisors, factorint, primerange
count = 0
for p in primerange(2,300000):
    if p % 12 != 1:
        continue
    K = (11*p+1)//4
    if not any(x % 11 == 4 for x in divisors(K)):
        continue
    for q in factorint(K):
        if q % 11 in (2,6):
            count += 1
            assert any(d % 11 == 8 for d in divisors((K//q)**2))
assert count == 4584
```
