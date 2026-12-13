# Review of short links through a common prime

**Pass.** I recompiled [ShortLink.lean](../../ESC/ShortLink.lean) at SHA-256 prefix `307f32d01ae5`. The theorem `shared` uses only `propext` and `Quot.sound`. The theorems `bound` and `mixed` also use `Classical.choice`. The checked bound allows any positive $Q$, odd $s,N$ and $0\le b<N$ once the displayed relation with positive $j$ holds. The checked solution uses [ProjectiveTensor.force](../../ESC/ProjectiveTensor.lean) with the second pair of rows below. The CRT construction, least-nonresidue assertion and first pair of rows remain paper or computational checks.

Take $s,t\equiv3\bmod4$ positive, $N>1$ odd, $Q$ prime. Use the reciprocal row at $s$ and direct row at $t$. The argument needs $Q\mid(sp+1)/4$, $NQ\mid(p+t)/4$, $1\le b<N$, and $kt=NQ+\varepsilon b$ with $\varepsilon\in\{1,-1\}$. No bound on $t$ is assumed.

## The bound

Subtracting $sp+1$ from $s(p+t)$ shows $4Q\mid st-1$, including at $Q=2$. Thus $st=4jQ+1$ with $j\ge1$. We have
$$
0<k=\frac{s(NQ+\varepsilon b)}{4jQ+1}
< sN\frac{Q+1}{4Q+1}<\frac{sN}{2}.
$$
Cross multiplication gives $(4jk-sN)Q=\varepsilon sb-k$. The coefficient is odd, so $Q\le |\varepsilon sb-k|<3sN/2$.

For a prime $N>7$ in class 3 modulo 4, choose primes $p>2N^2$ by Dirichlet as specified, in class 1 modulo 8 and each odd prime through $2N^2$ except $N$, in class $-1$ modulo $N$. The combined class is a unit by CRT and gives $p\equiv1\bmod840$. By reciprocity and the supplement for 2 every integer from 1 to $N-1$ has character 1, whereas $N$ has character $-1$. If $s<N$ the bound gives $Q<2N^2$. For $Q>N$, the reciprocal divisibility forces $Q\mid s+1\le N$, impossible. For $Q=N$ it gives $N\mid s-1$, impossible for $3\le s<N$. This excludes the specified template with $Q\ge N$. These primes have a Type II solution from $N\mid p+1$ and $4\mid N+1$. The obstruction leaves the full Type II exclusion untouched.

## Independent numerical checks

Trial division and Euler's criterion give prime $p=7257721$, $p\equiv121\bmod840$, first nonresidue $N=37$. I checked divisibility by the product of the two labels in each row.

| Row | Labels $a,b$ | Row value | Residues of $a,b$ |
|---|---|---:|---|
| Reciprocal 7 | $2,89$ | 12701012 | $2,5$ |
| Direct 51 | $29,3293$ | 1814443 | $29,29$ |
| Direct 39 | $1,40$ | 1814440 | $1,1$ |
| Reciprocal 119 | $45,74$ | 215917200 | $45,74$ |

The first pair of rows has product $37\cdot 2\cdot29\cdot89^2$. The factors 2 and 29 have positive character. The second product is $40\cdot45\cdot74=37\cdot60^2$. In each pair the direct row has equal residues and the reciprocal row opposite residues. Each reciprocal row by itself already witnesses a solution. This tests the arithmetic of the links without establishing a supply rule.

## Independent check of the stronger avoidance argument

[ShortAvoidance](ShortAvoidance.md) passes on paper. After removing the class 1 and all representatives in class 3 modulo 4, the nonzero squares still give at least $(N-1)/2-1-\lfloor(N-1)/4\rfloor$ choices for $v$. The discarded dual residues cost $O_\delta(N^{1-\delta/2})$, since each of the at most $N^{1-\delta}$ multiples has $\tau(i^2)\ll_\delta N^{\delta/2}$. For $Q=N$ the possible $t$ lie in a single residue class modulo $4N$ in $[1,N^2+N]$. Their count is at most $1+(N^2+N)/(4N)<N$ for large $N$. Each excludes at most one lift modulo $N^2$. The required CRT moduli through $2NS(N)$ outside multiples of $N$ are all coprime to $N$ and prescribe the same value 1, so this choice remains independent for every finite $S(N)\ge N$ fixed before $p$.

For $Q>N$ the bound puts $Q$ among the specified moduli. In $(4lk-N)Q=k\pm b$ we have $k,b<Q$, and only 1 in $(-2,2)$ is 1 modulo 4. Thus $Q=k+b$ and $1\le Q-N\le k-1$. The resulting representative $4l(Q-N)-1$ lies between 3 and $N-4$, justifying the restriction on $v$ itself. This argument leaves the fixed row and the full unbounded search open.
