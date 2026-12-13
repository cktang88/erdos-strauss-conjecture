# Independent review of the projected square classes

**Pass.** I rechecked [ProjectiveTensor.lean](../../ESC/ProjectiveTensor.lean) at SHA-256 prefix `ac95b58cc280` against [the note](../ProjectiveTensor.md) at `4494b873f77a`. All five theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The binary reduction, its dual and the extra obstruction below are on paper.

## Scope and controls

The two row identities give $t\equiv3\bmod4$, $K>0$ and $p\nmid K$. Every divisor gives a unit at $t$ as well. The minimum of a residue and its negative identifies exactly a single projective sign, including at 51. Equal squares alone would not suffice there. A negative orientation already solves the problem. On its exclusion, transfer at both ends gives a positive Jacobi product. The binary span produces the required integer product by taking parity prime by prime and using a squarefree target. The nonsquarefree progression uses an independently verified integer identity. In the dual direction a separating linear functional on the finite prime coordinates in use extends to a multiplicative sign. For the array of all rows one may likewise extend a basis of the column span by the missing target and complete it to a basis of the direct sum.

I trial-divided both input primes. At $7257721$ Euler's criterion first gives $-1$ at 37. Enumerating $1\le a<p/74$ and $0<s<p$ with $148a\mid s+p$ gave no $s\mid148a^2+1$. Listing divisors in both Type II tests gave no hit before index 15 and two second-test hits there, at $93025,35390601$. I reproduced the exact five cells by binary elimination in the prescribed order. Their residue pairs in table order are $(11,156),(89,89),(79,88),(29,29),(65,654)$. The verification uses ordinary congruences at 51.

At $2916841$ I counted 144 divisors, 132 residues and 38 occupied unordered pairs with distinct entries at 359. Their five distinct parity columns miss $\nu(729300)$ individually and in every two-column sum. Self-pairs add only zero. The group of units has order $358=2\cdot179$, so the [nontrivial coset tests](../Cosets.md) all miss by size. The three listed pairs give residue pairs $(23,336),(280,280),(155,155)$. The period $20420400=7\cdot4\cdot729300$ is divisible by 840 and coprime to the base point. The three-column minimum concerns this target at this one row. For example, $3+715=2\cdot359$ already gives an opposite pair there, and $i=r=5$ gives a Type II solution of this particular prime.

## An asymptotically sharp obstruction before elimination

For any $\epsilon>0$ there are Mordell primes with least nonresidue $N$ arbitrarily large such that **neither row type can even contain $N$ as a factor** at $t\le(4-\epsilon)N$. Every column there has zero $N$ coordinate, as does every appended column $\nu(j)$ for $1\le j<N$. The coefficient 4 is sharp for the first possible occurrence of that prime factor alone. For $N$ odd, the congruences $t\equiv3\bmod4$ and $pt\equiv-1\bmod N$ always specify a reciprocal row with $0<t<4N$.

To see the obstruction choose a prime $d\equiv5\bmod8$ larger than $10/\epsilon$ and 8. Choose a prime $N>d^2$ with
$$
N\equiv1\pmod4,\qquad 8N\equiv-1\pmod d.
$$
Put $d'=(8N+1)/d$. Then $0<d,d'<N$, both are less than $\epsilon N$ and both are $1\bmod4$. Choose a prime $p>4N$ congruent to 1 modulo 8 and every odd prime below $N$, and congruent to $d$ modulo $N$. All these choices follow by CRT and Dirichlet's theorem in reduced progressions. Quadratic reciprocity makes every smaller prime a residue at $p$, while
$$
\left(\frac{N}{p}\right)=\left(\frac{d}{N}\right)
=\left(\frac{N}{d}\right)=\left(\frac{-8}{d}\right)=-1.
$$
The last equality uses $d\equiv5\bmod8$. Thus $N$ is the least nonresidue. For a direct row to have $N\mid K$ one needs $t\equiv-d\bmod N$, and for a reciprocal row $t\equiv-d'\bmod N$. Since $t\equiv3\bmod4$, the first such offsets are exactly $4N-d$ and $4N-d'$.

One may insist these primes have a separate Type II solution by prescribing $p\equiv-1\bmod Q$ at a fresh prime $Q>N$ with $Q\equiv3\bmod4$, then taking $p>12i^2+1$ for $i=(Q+1)/4$. The first test works at $r=i$. Thus this obstacle constrains a uniform least-nonresidue construction without the complete Type II exclusion. It leaves unrestricted offsets and the full implication available. A useful next test is to seek relations at the two **first** offsets containing $N$ and their translates by $4N$, retaining all larger primes that have to cancel.
