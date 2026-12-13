# Review of shared odd divisors

**Pass.** I checked [SharedHe](../SharedHe.md) at SHA-256 prefix `eecb0ea6d363` against [Adeel's HeAlmostAll.lean](https://github.com/Adeel-19U/erdos-straus-lean/blob/fa8114f306dd0d07557a528289101219b32b21dc/optimality/Optimality/HeAlmostAll.lean), still the repository head at the check. The two reduction theorems use odd $q$, including composite $q$, and require the affine expression to be divisible by four. This follows for $p\equiv1\pmod4$, $e\equiv3\pmod4$. The separate avoidance predicate quantifies over primes, and the asymptotic theorem takes `SieveHe` as a hypothesis. Neither enters this calculation. I checked the source without building the external project.

## Arithmetic

For the fixed row, expanding the bound in the note gives $e(e-89)\le0$ for $e>44$. I enumerated the even $k$ from 2 through $\lfloor(e^2+45)/e\rfloor$ for each $e=3,7,\ldots,87$ and tested divisibility by $ke-1$. Exactly $(e,k)=(3,18),(15,18),(47,16),(59,4)$ survive, giving the four tabulated residues.

For the reciprocal row, put $k=2a,b=2c$ in the paper's identity. Then $2(ac-11)e=a+c$, so $0<6(ac-11)\le a+c\le ac+1$. This leaves $ac=12,13$. The unordered factor pairs $(1,12),(2,6),(3,4),(1,13)$ yield only one integral $e$, namely 4, outside the allowed class.

At $e=47,q=751$ the prime $39238201$ gives $(j,r)=(12,13062)$ in [FixedAt](../../ESC/Transfer.lean). At $e=59,q=235$ the prime $2315161$ gives $(15,2463)$. Both examples survive the four early tests, have $(11/p)=-1$ and miss the norm at 11. Neither is a Core example.

## Testing partial sharing

On the [68 norm misses at 11](../SafePrime.md) and offsets $3,7,\ldots,99$, allowing precisely one shared prime factor gives 16 inputs with only a fixed hit, 13 with only a reciprocal hit, 20 with both and 19 with neither. For each $F=p+e,ep+1$ and $N=p^2+44$ I tested odd $q\mid F$ with $e\mid q+1$, $\ell=\gcd(q,N)$ prime, $z=q/\ell>1$ and $\gcd(z,N)=1$. I cross-checked by enumerating primes $\ell\mid\gcd(F/4,N)$ and odd divisors $z>1$ of $F/(4\ell)$ coprime to $N$.

At $p=28921,e=47$ the reciprocal test uses $q=3\cdot31=93$. At $p=60601,e=19$ the fixed test uses $q=5\cdot433=2165$. The former shows why dropping whole divisibility changes the reciprocal conclusion. The 19 remaining inputs only miss this bounded partial-sharing test.
