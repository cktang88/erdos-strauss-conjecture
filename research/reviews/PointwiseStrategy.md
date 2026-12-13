# Review of the binary comparisons and a stronger row test

**Pass after clarification.** I replayed [the Lean module](../../ESC/PointwiseStrategy.lean) at SHA-256 prefix `7dd1981cfd01` and checked [the revised argument](../PointwiseStrategy.md) at `7630bf594e64`. Both public theorems use only `propext`, `Classical.choice` and `Quot.sound`. The binary criterion, computations and strengthening below are outside Lean.

## Logic and attempts to falsify the claim

Cancellation uses that both character products are 1 under failure. This also proves the common factor is nonzero, even though no explicit coprimality is stipulated. The induction at step $m+1$ uses comparisons at $2m+1,2m+2$, and its second multiplication index $2m+1+h$ is even and strictly below $2n+h$. The formal proof requires no comparison at zero.

For a single binary list the sign of $-1$ is negative since $t\equiv3\bmod4$. Two projected labels coincide exactly when their indices differ by a multiple of $h$. Checking shift $h$ suffices by chaining, including when the list wraps several times. The last possible shifted comparison begins at $B-h-1$. For $j\ge1$ equality $2^j=B-h$ cannot occur since $B-h$ is odd. I exhaustively compared the two predicates for $1\le L\le8$, every odd $h$ from 1 through $2^L+1$, and every bit vector. The direct test checks parity of the popcount of the bitwise intersection of the mask with $i$ XOR $(i+h)$ for all $0\le i<2^L-h$. No disagreements.

I verified primality of every factor and of $p$ by recursive Lucas tests. For the latter, the distinct prime factors of $p-1$ are $2,3,13,815527,8255783$, and 29 has order $p-1$. The 128 divisor subsets of $K$ give 39 residues, none opposite. The distinction from the full direct offset matters. Among divisors of $pK$ I found the opposite pair $113,83p$, now included in the note.

## Additional forcing at complete projected support

Suppose the hypotheses of the binary criterion hold with $B>h$, **at least one negative bit**, and the powers of $g$ and their negatives exhausting the units modulo $t$. Write $Q=\prod_j q_j$. Then a miss on the full direct row or the reciprocal row implies
$$
\text{every prime dividing }K/Q\text{ is }1\bmod t,\qquad
4g^{B-1}\equiv1\bmod t.
$$
On the direct row it also implies $p\equiv1\bmod t$. The reciprocal test here allows any two opposite divisors of $K$. Dividing both by their gcd, a unit modulo $t$, produces a pair whose product divides $K$.

To prove this, absence of an opposite pair makes the bit function a well-defined function $F$ on indices modulo $h$. It is nonconstant because $f(0)=0$ and some $f(2^j)=1$. Let $u$ be any prime divisor of $K/Q$, or $p$ on the full direct row. Each $uX_i$ is still allowed, even for a repeated prime. Write $u=(-1)^e g^k$ modulo $t$. A miss implies
$$F(i+k)=F(i)+e\pmod2$$
for all indices. Iterating $h$ times gives $e=0$ by oddness. If $k$ is nonzero modulo $h$, the period $d=\gcd(k,h)$ is at most $h/3$. Apply the digit criterion for equality at shift $d$ to the same bit function, now with $B>2d$. It forces all bits zero, a contradiction. Therefore $u\equiv1\bmod t$.

Finally $4K\equiv1\bmod t$ follows from the reciprocal equation or from the direct equation and $p\equiv1\bmod t$. Hence $4Q\equiv1\bmod t$. Since both 4 and $g$ have positive Jacobi symbol, the sign in $Q=\pm g^{B-1}\bmod t$ is positive. This proves the assertion.

In particular, at $t=79$ with six bits and a generator of order 39, $4$ has order 39 whereas $g^{63}$ has order 13. Thus **every** such list with a negative bit forces a solution on either full row. The prescribed generator pattern still needs an arithmetic source at a general prime.
