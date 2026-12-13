# Referee report on the offset 31 test

**Pass for the Lean results and both actual rows.** I replayed [InverseCenter.lean](../../ESC/InverseCenter.lean) at SHA-256 prefix `e0cf8e716c8a` with axiom checks on all nine declarations, including the private tables. All used only subsets of the three standard axioms. [The note](../InverseCenter.md) correctly limits the formal equivalence to the reciprocal row.

## Arithmetic and scope

Since $40^{-1}=7\bmod31$, $T\equiv7$ and $H\equiv7p$. The nonresidue orbits for $z\mapsto7/z$ are $(3,23),(6,27),(11,26),(12,29),(13,22),(15,17),(21),(24,30)$. Each has a table entry. The displayed pairs use $xy\mid10$, so allocating $zx,y$ consumes no second copy of $z$. Conversely $31\nmid ab$ in any reciprocal hit. The two entries have opposite quadratic characters, and splitting off a divisor of 10 preserves the negative sign even at repeated prime factors. This validates necessity as well as sufficiency.

For the general paper criterion one should specify $m\nmid T$ when using $R\cup TR=S$ as an exact coverage condition. This is automatic for the reciprocal rows and for the direct rows considered here, where $p\ne m$. Otherwise coverage of all nonzero square classes means $S\subseteq R\cup TR$. At $m=3,G=1,T=3$ one has $R=S$ but $TR=\{0\}$. Also a nonunit row can allow two zero residues as an opposite pair. The use of independent divisors $x,y\mid G$ in the quotient set causes no budget issue. Cancel their gcd first, then the coprime reduced product divides $G$.

I enumerated ratios with $xy\mid10$ directly. The nine residues agree with the note, and the only completing multipliers are $4,7,8,9,14,20$. Division by 7 gives exactly the stated six classes of $p$.

## Density and controls

For any nonresidue prime $\ell>5$ modulo 31, $\ell\mid H$ and $\ell\mid T$ prescribe respectively $-31$ and $-31^{-1}$ for $p\bmod\ell$. Both are units and distinct because $\ell\nmid960$. A fixed finite collection is independent in the limiting distribution over primes in each indicated progression by CRT and the prime number theorem for fixed progressions. Taking the finite product first and then enlarging the collection is valid. This proves the asserted density statements, with no uniform estimate or consequence for primes conditioned on complete Type II failure.

Trial division confirmed primality and both factorizations of $T$. For each $m=3,7,\ldots,31$ I enumerated coprime ordered pairs with product dividing $X$ or $K$ and sum divisible by $m$. The only hits were the two orders of $(1,41570)$ at $m=31$ in the reciprocal row for 2451289. The primes have residues 26 and 7 modulo 31. Neither belongs to the six simultaneous coverage classes.

## Extra unconditional direct family, on paper

Suppose $p\equiv9\bmod40$ and $p$ is a nonsquare modulo 31. If $H$ has **any divisor** $D$ in the six completing multiplier classes, take $q=H/D$. This $q$ is negative at 31, because $D$ and 7 are squares. Since $R\cup DR=S$, write $-q\equiv D^e y/x$ with $e\in\{0,1\}$ and $xy\mid10$. Then $qx,D^e y$ are opposite and their product divides $10H$. This supplies the direct test without any hypothesis on the remaining factors.

In particular $p\equiv529\bmod840$ forces $7\mid H$, so **every nonsquare class modulo 31 in this progression succeeds directly**. Take $D=7$. At $p=3049$ the pair $(55,7)$ has sum 62 and product dividing $770=(p+31)/4$. Alternatively $p\equiv129\bmod160$ forces $4\mid H$, giving the same conclusion with $D=4$. These sufficient tests leave unrestricted existence open.
