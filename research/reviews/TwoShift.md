# Independent review of the three Type II searches

**Verdict, December 12, 2026 UTC.** I found no gap in the final [proof](../../ESC/TwoShift.lean) or [search description](../TwoShift.md), SHA-256 prefixes `f07a0fec39e9` and `5de907cc9873`. The result is an exact Type II test. It leaves open whether all residual primes pass this test or admit a Type I witness.

## The cutoff and its endpoints

The starting point is [Transfer](../../ESC/Transfer.lean). Its fixed row uses $x=M+j$, with $1\le j\le M$. Hence $0<x<p$ and one may recover a certificate using either of the two multiples of $p$. This justifies using $h,k\ge n$ when the dual row misses every positive index below $n$. The proof of `ordered_pair` may reverse $h,k$ because
$k^2=(h+k)k-hk$ is a multiple of $w$. The ordered factorization imposes no extra restriction on a witness.

Writing $w=h^2/r$ gives $hk=w(M+j)$ and $h+k=(4j-1)w$. Thus

$$
0\le(h-n)(k-n)=n^2-w\big((4n-1)j-M-n\big).
$$

Since $n\ge1$ and $j\ge m$, substituting $m$ weakens the upper bound on $w$. The hypothesis $(W+1)(4nm-M-m-n)>n^2$ forces a positive coefficient, giving $w<W+1$. The two row endpoints are excluded, and $W$ is included. Taking $W=0$ is legitimate under the strict hypothesis.

The strict inequality matters. For $p=5$ and $m=n=1$, $W=0$, the two sides of the cutoff are equal. The three ranges are empty, but the dual hit $h=r=1$ exists. I verified this example after importing the rebuilt module.

```lean
import ESC.TwoShift
open ESC ESC.TwoShift ESC.Transfer

example : (1+1+1)*(0+1) + 1^2 = 4*1*1*(0+1) ∧
    ShortII 1 ∧ ¬ ThreeRows 1 1 1 0 := by
  refine ⟨rfl, Or.inl ⟨1,1,by decide,by decide,?_⟩,?_⟩
  · unfold DualAt
    decide
  · rintro (⟨j,r,hj,hlt,_⟩ | ⟨h,r,hh,hlt,_⟩ | ⟨w,h,k,hw,hlt,_⟩) <;> omega
```

For the converse, $w\mid h^2$ and $h>0$ give $w>0$ and $\gcd(4w,4h-1)=1$. Reducing $4w(p+4r)$ modulo $4h-1$ therefore proves the dual test when $r=h^2/w$. This direction needs no cutoff estimate. With $A=4-1/(W+1)$, the smallest admissible common index is $\lfloor(1+\sqrt{1+AM})/A\rfloor+1$. For $W=\lfloor M^{1/4}\rfloor$ this makes $2(n-1)+W=\sqrt M+O(M^{1/4})$. The extra factorizations can change the running time substantially.

## Independent enumeration

I used SymPy primality and divisor enumeration over the six classes modulo 840 below $10^7$. I removed inputs with opposite divisor residues of $p(p+t)/4$ at $t=3,7,11$. I then checked divisors of $i^2$ and $(M+i)^2$ directly to find the first original index $i$. For each $w<i$, I factored $4pw+1$ and tested every divisor up to its square root, including composite divisors. For each improvement I explicitly checked $h\ge i$, $h+k+w\ge4iw$, $4w\mid h+k+w$ and $hk=w(M+j)$ with $j=(h+k+w)/(4w)\le M$. The argument for omitting the second check from the published loop is now explicit in the search description.

| First index across three searches | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Number of primes | 1037 | 667 | 315 | 371 | 182 | 68 | 12 | 23 | 5 | 1 |

Of 2,681 primes, 2,240 had a strict improvement. The unique maximum is 15 at $1450849$. The two specified cases changed from 15 to 2 at $7257721$ and from 27 to 4 at $8803369$. I separately checked in Lean that `early_factors` followed by `ThreeRows.shortII` proves `ShortII` at both values of $M$. All six public theorems in the rebuilt module use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The histogram is a finite computation outside Lean.

## Source check

[Dahan, Theorem 2.1(ii), proof step 1](https://arxiv.org/pdf/2611.08717v1#page=9) already has the product identity at $w=a^2\alpha$, $h=a\alpha u$, $k=a\alpha v$. Its theorem assumes primes congruent to 1 modulo 24. The local equivalence assumes a prime $4M+1$ and proves the joint cutoff. [Hughes, revision 1696f82](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) instead bounds residue supports in a fixed-shift sieve. Neither external project is needed by the Lean proof.
