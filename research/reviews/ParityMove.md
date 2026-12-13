# Referee check of the parity move

**Pass.** I replayed [ParityMove.lean](../../ESC/ParityMove.lean) at SHA-256 prefix `f9517cd484b5` and checked [the note](../ParityMove.md) at `5b7f62081677`. All seven public theorems use only a subset of `propext`, `Classical.choice` and `Quot.sound`. The progression argument and the examples below are on paper.

## Hypotheses and scope

The old miss uses the strict bound to rule out the only possible short divisor $s=p-2h$. Indeed $4dN=4dp^2+(4dr)^2$ reduces to $(16d+1)h^2$ because $p\equiv2h$ and $4dr\equiv h$ modulo $s$. This does not require the Jacobi sign. The move itself does not need the old miss. The congruence $r^2\equiv3\bmod H$ ensures that every retained divisor divides the second norm. Since $p\equiv1\bmod3$ none of them is divisible by 3. Thus for $s\equiv3\bmod4$ among them, reciprocity gives $(s/3)=-(3/s)=-1$. This justifies the lift to the factor 3 even for composite $s$. The target belongs to the permitted set by the sign and the full count gives it by equality of finite sets. Counting divisors with repetitions of a residue would be insufficient.

The parity argument uses odd $d,r$ to apply [AllParity.exact](../../ESC/AllParity.lean) at both odd parts. The original bound implies $p>12d$ as needed for the new row. The ordered conclusion has the additional Core and First hypotheses. No unconditional surviving input was established. In the progression construction $L$ cannot equal $d$, and $L\equiv11\bmod12$ implies $L\nmid840$. The two Hensel lifts have unit derivatives. For $d\equiv3\bmod4$ the odd exponents are a complete residue system modulo the odd order $(d-1)/2$ of $g^2$. For $d\equiv1\bmod4$ the odd powers of $g$ are precisely the nonsquares. The CRT choice of $h$ makes $p-h\equiv4d\bmod8$ and $d\mid p-h$, so $r$ is odd. All requirements hold eventually with $h$ fixed. In the example $6$ has order 10 modulo 11 and $47\equiv6^2\bmod11$.

I recomputed the maximal shared divisor 47, primality, factorization and all 16 distinct residues at $p=1407841$. The target 71 is absent.

## The count cannot be weakened by one in general

A stronger countercheck uses
$$
p=83856874921,\quad d=11,\quad r=1905837677,\quad h=17133.
$$
Here $p$ is prime, $p\equiv1\bmod840$, $p\equiv6\bmod11$, $(11/p)=-1$, $p=44r+h$ and $177h^2+2h=51956559219<p$. The maximal shared divisor is
$$
H=\gcd(p^2+44r^2,r^2-3)=82547=23\cdot37\cdot97.
$$
The support is $\{3,15,23,31\}$ and the permitted set is $\{3,15,23,27,31\}$. Thus precisely one class is missing. The entire second norm factors as
$$
p^2+132=7\cdot23\cdot37\cdot97\cdot12169647891532337.
$$
Trial division through the integer square root verified primality of $p$ and every displayed prime factor. Enumerating the 32 subset products gives the residues modulo 132
$$
1,7,17,19,23,25,29,37,41,43,47,59,65,79,97,101,119,127.
$$
The target $-p\bmod132=71$ is absent even after allowing the whole quotient. Both parities are therefore even. This prime has a dual hit at $i=36$ since $81\mid36^2$ and $143\mid p+4\cdot81$. Hence the sharpness example applies to the sufficient condition without Core.
