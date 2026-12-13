# Independent review of the mixed quadratic forms

I reviewed [VariableForm.lean](../../ESC/VariableForm.lean), the [note](../VariableForm.md) and [script](../../scripts/variable_form.py) at SHA-256 prefixes edafa4f417be, c9d976162b37 and 83be336a34e6. Lean 4.36 checked all five public theorems with only propext, Classical.choice and Quot.sound. The square-scale exclusion requires coprimality. Without it, take $p=2521$, $a=d=11$ and scale both coordinates of a representation of $p$ by 11. Then $d$ divides both coordinates and $(d/p)=-1$.

## Two distinct negative primes for every supplied seed

The distinctness assertion admits a stronger **paper proof**. No minimality of $q$ is required. With the hypotheses of the checked linked-prime theorem write
$$
D=ax-by,\quad E=ax+by,\quad U=ay+bx,\quad V=ay-bx,\quad \chi=(\cdot/p).
$$
As $p\equiv1\bmod8$, both $-1$ and $2$ are squares modulo $p$. Every odd prime dividing either $x$ or $y$ has positive character by the square-scale lemma at scale 1 and the strict coordinate bounds. Hence $\chi(x)=\chi(y)=1$. Now
$$
xU=yD+bp,\qquad xV=yE-bp.
$$
Thus $\chi(U)=\chi(D)$ and $\chi(|V|)=\chi(E)$. Since $\chi(DE)=-1$, **one representation of $pq$ has both coordinates of negative character**. Take $D,U$ or $E,|V|$ accordingly. A common prime divisor would have square dividing $pq$, impossible for distinct primes $p,q$. Select a negative prime divisor $r$ of the first coordinate and $s$ of the second. Both are at least 11 and divide neither $p$ nor $q$ (a divisor $q$ of one coordinate would divide both). Reduction of the sum of squares modulo either prime gives $(r/q)=(s/q)=-1$ just as in the original argument. The two primes satisfy
$$
r\ne s,\qquad r^2+s^2\le pq,\qquad 2\min(r,s)^2\le pq.
$$
Consequently $8q<p$ suffices for **one** new coefficient below $p/4$ and $16q<p$ for both. The perpendicular coordinate gives the analogous congruence using $y$ instead of $x$. This proves an extra supply statement. The seven failures below still obstruct a general rescue using only this support.

## Independent census

I used a separate C++ implementation with trial division on all six Mordell progressions below $10^7$. I built the divisor residues of each early square by adjoining each prime factor twice. I factored the four coordinates separately. To test a coefficient $d$ I looped over $a>0$ with $2ad<p$ and $0<s<p$ in the progression $s\equiv-p\bmod 4da$, keeping $(s+p)/a<p$ and $s\mid4da^2+1$. Indeed $s+p=4dua$ implies $p^2+4du^2\equiv4du^2(4da^2+1)\bmod s$ and $(s,4du)=1$. The strict bound on $s$ comes from the short-factor lemma.

I obtained 939 and 793 inputs in classes 1 and 4 modulo 5, respectively, all supplying at least two negative primes. The mixed-prime hits were 577 and 457. Including $q$ left 25 and 27 misses. Allowing every divisor of the full product left 3 and 4. The same seven inputs survived arbitrary multiplicities. Counts of admissible negative coefficients in that final test were as follows.

| $p$ | $q$ | Coefficients |
|---:|---:|---:|
| 427249 | 17 | 66 |
| 655561 | 17 | 128 |
| 2136289 | 37 | 357 |
| 3597049 | 37 | 156 |
| 3928681 | 53 | 190 |
| 6884641 | 29 | 343 |
| 9663889 | 101 | 122 |

These finite results pertain to the four preliminary exclusions. No failure under Core has been established.
