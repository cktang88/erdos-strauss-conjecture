# Prime factors across a block of denominators

[Lean proofs](../ESC/Blocks.lean) · [Opposite residues](Saturation.md) · [Character test](Character.md) · [Open step](Pointwise.md)

**Block estimate.** Let $p=4M+1$ be prime, $p\equiv1\pmod8$ and $H\le M$. Suppose $J(d,p)=1$ for $1\le d\le4H$. Let $C$ be the number of completable denominators among $M+1,\ldots,M+H$ and let $\Omega_-(b)$ count prime factors of $b$ with character $-1$ modulo $p$, including multiplicity. Then `ESC.Blocks.paired_block_bound` proves

$$
2C\le\Omega_-\left(\binom{M+H}{H}\right).
$$

For $1\le j\le H$ write $x_j=M+j$ and $t_j=4j-1$. Since $4x_j=p+t_j$, the character of $x_j$ equals that of $t_j$, hence is positive. By [the necessary character test](../ESC/Character.lean) a completion supplies a nonresidue prime $q\mid x_j$. Removing one occurrence leaves a cofactor with negative character, so at least one more occurrence is needed. This is `two_of_complete`. All such primes exceed $4H$. A prime this large cannot divide two different terms of the block, since it would divide their difference. Add the counts using

$$
\prod_{j=1}^H (M+j)=H!\binom{M+H}{H}.
$$

The factorial contributes no negative factors. In Lean `completed M H` indexes the same block starting at $i=0$, so $j=i+1$.

## Why many large primes need not help

For **arbitrary** $H,B,K$ and any lower bound on $p$, `rich_blocks` constructs a solvable prime $p\equiv1\pmod{840}$ above that bound with $H\le M$ and $J(d,p)=1$ for $1\le d\le4H+B$. Each $x_j$ simultaneously has a set $S_j$ of $K$ distinct prime factors satisfying

$$
q>4H+B,\qquad q\equiv1\pmod{t_j},\qquad J(q,p)=1.
$$

These give $KH$ distinct primes in the binomial coefficient. For $b=x_j$ or $b=px_j$, `delete_neutral` shows that deleting their product from $b$ preserves **exactly** the residues of all divisors modulo $t_j$. Indeed, write a divisor of $b$ as a divisor of the deleted product times a divisor of the remaining cofactor. Every divisor of the product is 1 modulo $t_j$. This also leaves the opposite-residue test unchanged.

To construct the primes, start with $L=840(4H+B)!$. The [sieve-depth lemma](../ESC/SieveDepth.lean) provides a prime $a\equiv1\pmod L$ and an $s\mid a+1$ with $4\mid s+1$. The class $a$ modulo $Ls$ is coprime to that modulus, and the pair $(1,1)$ gives a solution throughout the class at prime inputs. Starting from this progression, for each $t_j$ choose $K$ fresh primes $q\equiv1\pmod{t_j}$ larger than the current modulus, $4H+B+4$ and $t_j$. Each step extends the progression by $p\equiv-t_j\pmod q$, still a unit class. Apply Dirichlet's theorem again to obtain $p$. Reciprocity gives $J(q,p)=J(-t_j,q)=J(q,t_j)=1$. Periodicity in the lower argument modulo $4d$ gives all the specified small positive characters.

This separates **the number of large prime factors** from the residues they must supply. The construction does not control the remaining cofactors. In particular it does not exhibit primes failing every shift of arbitrarily long blocks, or rule out bounds depending quantitatively on the size of $p$.

## Finite tests

* The factor two is sharp at $p=97$, $H=1$. The denominator $25=5^2$ has $J(5,97)=-1$, and $1+5$ is divisible by 3. The two occurrences can be the same prime.
* At $p=131041$, $H=4$, the denominators are $181^2$, $2\cdot16381$, $3\cdot67\cdot163$ and $4\cdot8191$. At offsets $3,7,11,15$, respectively, one can delete $181,16381,67,8191$. The binomial coefficient has six prime occurrences, all of positive character. Every offset in the block fails.
* At $p=141241$, $H=4$, the binomial coefficient contains two negative prime occurrences, $79$ and $149$, both from $35313=3\cdot79\cdot149$. The four divisor supports of $px_j$ are $\{1\}$, $\{1,2,4\}$, $\{1,2,3,6,7\}$ and $\{1,2,4\}$. All miss their negatives. Thus even the supply of two nonresidues at one denominator need not give a hit.

Reproduce these computations with SymPy. They are separate from the general Lean theorems.

```python
from sympy import binomial, divisors, factorint, isprime, jacobi_symbol

for p, H in [(97, 1), (131041, 4), (141241, 4)]:
    assert isprime(p) and p % 8 == 1
    assert all(jacobi_symbol(d, p) == 1 for d in range(1, 4*H+1))
    M = p//4
    neg = [q for q, e in factorint(binomial(M+H, H)).items()
           for _ in range(e) if jacobi_symbol(q, p) == -1]
    print(p, neg)
    for j in range(1, H+1):
        x, t = M+j, 4*j-1
        S = {r % t for d in divisors(x) for r in (d, p*d)}
        print(t, factorint(x), sorted(S), any(-a % t in S for a in S))
```

## Source check, December 12, 2026 UTC

[Newton, Theorem 5.3](https://doi.org/10.5281/zenodo.23760689) constructs simultaneous obstructions to using smooth divisors of $x_j^2$. The present argument counts nonresidue occurrences in the product and forces arbitrarily many removable **large** primes at all the given shifts. [Bebeshin's abstract](https://doi.org/10.5281/zenodo.24618561) concerns prescribed support in successful ratios at selected shifts. [Liu's abstract](https://doi.org/10.5281/zenodo.24885114) reports distribution results over primes. Neither supplies pointwise control of the unforced cofactors here.

[Hughes, Lean revision 1696f82](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/Challenge.lean#L297-L311) counts systems of allowed residues for failed Type II shifts. [Pasky's short-block note at 47629cb](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/bsG_short_block.md) discusses an adjacent divisor problem with a different congruence. The [GPU notebook at 5047aa3](https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/erdos_colab_gpu_sieve.ipynb) describes a finite sieve. These external projects were inspected and are not assumptions of the local proofs.

All four public theorems in `Blocks.lean` checked against project base `e60a215` with Lean 4.36, using only `propext`, `Classical.choice` and `Quot.sound`.
