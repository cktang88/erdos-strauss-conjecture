# Independent review of tensor equivalence and CRT fibers

December 12, 2026 Chicago. I recompiled [Tensor](../../ESC/Tensor.lean) at SHA-256 prefix `dc246bfbaffc` and [Fiber](../../ESC/Fiber.lean) at `d641b2ab683c`. All 13 public results checked with only subsets of `propext`, `Classical.choice` and `Quot.sound`. **No gap found.**

## What is invariant

Independent trial division confirmed both primes, their two cofactor factorizations, and $p\equiv169\pmod{840}$. In both rows $167^{(p-1)/2}\equiv-1\pmod p$ and $(-p)^{-1}\equiv115\pmod{668}$. Here 167 is a negative prime chosen for both rows. The respective least nonresidues are 19 and 13. For both primes, at $t=3,7,11,15$ the divisor supports of $p(p+t)/4$ are respectively $\{1\}$, $\{1,2,4\}$, $\{1,3,4,5,9\}$ and $\{1,2,4,8\}$. Each misses its negative. These four filters hold independently of the tensor example.

The two input lists modulo 115 are $(1,19,63,47)$ and $(1,111,17,47)$. I checked all 16 products using the same output permutation. It fixes 52 and 47, sends 86 to 109, and is multiplicative on units since the Legendre symbol modulo 23 is multiplicative and $24^2\equiv1\pmod{115}$. It is an involution on all outputs. Multiplicativity need not extend to nonunits, as $f(23\cdot19)=92$ while $f(23)f(19)=23$ modulo 115.

Over every field the same permutation gives an invertible change of basis on the output leg. Consequently every spectral point invariant under mutual tensor restriction has equal values on the two tensors, also on their powers. This conclusion on paper follows from the definition of invariance alone. [OpenAI family 379](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) concerns Euclidean prices. It supplies no assertion about a specified arithmetic output. The example leaves target-preserving constructions open.

With indices starting at zero, the modulo-23 hits in both tables are $(0,2),(2,0),(2,3),(3,2)$. The modulo-5 hits are $(0,0),(1,1),(2,3),(3,2)$ on the left and $\{0,1\}^2$ on the right. Hence the joint counts are two and zero, giving scores 176 and zero. The left target arises from $37783\cdot717877=27123546691$.

## CRT certificate

The translation from two independent divisors $u,v\mid m$ uses $D=u(m/v)\mid m^2$. In the converse direction the stronger product condition $uv\mid m$ already suffices. Combining two residue tests requires the **same** pair in both coordinates and coprime moduli. The capacity bound counts distinct units in one fiber. Equality does not force a hit. At prime $t$ a split with $a=1$ gives the ordinary density bound and $b=1$ recovers exact overlap.

For $p=1201,t=159,q=11,m=4340$, I counted 24 divisor residues of $m$ and 44 of $qm$ among 104 units. In class 5 modulo 53 the first list has exactly $5,217$ and the signed second list comes from $14$. Modulo 3 their supports are $\{1,2\}$ and $\{2\}$. In particular $5+11\cdot14=159$ and $5\cdot14\mid4340$. The resulting denominators $310,9548,57335740$ give $4/1201$ by exact rational addition.

All three example rows pass $11t^2<p^2$ and $44z^2<p^2$ for every prime $z\mid K_t$, with respective largest prime factors 37783, 49331 and 31. None of their $K_t$ has a divisor congruent to $-1$.

I independently reproduced the [finite comparison](../../scripts/fiber.py) using SymPy prime generation, opposite divisor supports of $p(p+t)/4$ at all four early shifts, factorization of $K_t$ and explicit signed residue sets for each coprime split. Among 1,732 inputs through $10^7$ and 44,357 retained rows at $19\le t\le199$, there were 6,191 hits. Density detected 1,700 rows at 1,126 inputs, proper splits detected 1,483 rows at 1,035 inputs, and their union detected 2,277 rows at 1,309 inputs. For any given proper split, global strict density implies at least one successful fiber by summing over all unit classes in the first coordinate. Of the 3,043 hits admitting a split, 1,560 escaped both bounds. This comparison takes $q=1$ throughout.
