# Independent review of the fiber experiments

**Both scripts reproduced.** For [fiber.py](../../scripts/fiber.py), SHA-256 prefix `b7e76c700bca`, I independently used SymPy primes and factorizations, direct opposite-divisor tests on $p(p+t)/4$ for the initial filters, then built each residue set $S$ by adjoining one prime factor at a time via $S\gets S\cup rS$. In each fiber I compared the number of units in both $S$ and $-S$ to the number in neither. Strict excess is equivalent to exceeding capacity. The use of distinct residues is essential.

Among 1,732 inputs, 44,357 rows remained after the filters. The 6,191 hits covered 1,698 inputs. Global density, proper CRT capacity and their union respectively gave 1,700, 1,483 and 2,277 rows on 1,126, 1,035 and 1,309 inputs. Of 3,043 hit rows admitting a proper split, 1,560 missed both bounds (1,494 and 1,057 inputs respectively). Summing over fibers shows that global density implies success on every available split. The hit count concerns unrestricted opposite pairs. At $p=9601,t=175$, the only divisor $D<K$ of $K^2$ with $t\mid4D+1$ is 4856, which fails $4D>t^2$.

## Exhaustion at 14401

For [fiber_limit.py](../../scripts/fiber_limit.py), prefix `e2ac66062f75`, I rederived all 26 sorted triples by looping over $p/4<x\le3p/4$ and $y\ge x$ with $px<(4x-p)y\le2px$. I retained integral $z=pxy/((4x-p)y-px)$. Every reciprocal solution supplies a denominator $n=pK$ with $4n-p=p^2t$. The ten resulting offsets are 11, 39, 191, 527, 759, 1223, 1407, 3327, 12911 and 38175. All admit opposite divisors. None passes the strict capacity bound, even allowing every proper divisor $a\mid t$ with capacity $\varphi(t)/\varphi(a)$ under reduction of units modulo $a$. The maximum reaches equality at 39, 759, 1407, 3327 and 38175. For any $K=qm$, divisors of $m$ and $q$ times divisors of $m$ both belong to the full divisor support. Hence smaller lists cannot evade the obstruction. This covers $b>1$ only.

## A stronger finite test

The arbitrary proper divisor extension improves the union to 2,391 rows and 1,340 inputs. **Odd prime-order subgroups can escape 14401.** At $t=1407$, $K=5065552$, the subgroup $H=\{1,37,1369\}$ contains the residues of divisors $1,1444,14032$. Another divisor, 38, represents $-1369$. Four occurrences across $H,-H$ exceed three, and no divisor is $-1$.

I tested every odd prime $k\mid\varphi(t)$, every generator $g\ne1$ with $g^k=1$ and every unit $c$ modulo $t$. The criterion $|S\cap(\pm c\langle g\rangle)|>k$ gives 3,317 rows and 1,507 inputs alone, or 3,599 and 1,541 combined with the original union. This extension is an experiment outside Lean. If a projection kernel contains such a subgroup, summing over paired subcosets proves that any strict projection excess already implies an excess on a subcoset.

The targeted live arXiv and GitHub searches for saturation and CRT yielded no extra pointwise guarantee. [Dahan's composite witness sieves](https://arxiv.org/abs/2611.08717) provide the relevant comparison for residue methods.
