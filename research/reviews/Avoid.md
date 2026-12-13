# Independent review of the finite escape estimate

I checked [Avoid.lean](../../ESC/Avoid.lean) at SHA-256 prefix `caaf7cc024ce` against [the note](../Avoid.md) at `30f2e71099f0`. **The statements and the obstruction pass.** A fresh Lean 4.36.0 run of the module with axiom checks on the six public results used only `propext`, `Classical.choice` and `Quot.sound`.

## What is forced

If a listed prime divides $p$, it hits no cofactor because $4q(m+pj)\equiv1\pmod p$. All other listed primes cover one class of indices each. The cost adds independent upper bounds and can overcount since these classes can meet. There are 26 primes in $[11,127)$ with total cost 100. Every cofactor left after deleting these positions has a negative prime factor at least 127 by the Mordell character restrictions. Two such positions in a block of length 127 differ by at most 126, ruling out the same selected prime. Requiring the positive cofactor below $p$ needs the initial block and the bound $t<4q$. A selected prime outside a further list does not imply that its full cofactor is coprime to that list.

## Independent all-index test

I used direct sorted denominator bounds, avoiding the squared divisor enumeration in the note. For a sorted solution with least denominator $x$, put $U=4x-p$ and $D=px$. From $U/D=1/y+1/z$ one gets $D/U<y\le2D/U$ and $z=Dy/(Uy-D)$. Any hit in either test produces a solution containing the distinguished denominator, which may occupy **any** of the three slots. Along this progression the two distinguished denominators are affine functions
$$X_{t_j}=(p+t)/4+qj,\qquad pK_{t_j}=pqm+p^2qj.$$
Thus no bound on $j$ is needed.

```python
p, q, t, m = 2521, 11, 27, 1547
solutions, candidates = [], set()
for x in range(p//4+1, 3*p//4+1):
    U, D = 4*x-p, p*x
    for y in range(max(x, D//U+1), 2*D//U+1):
        z, rem = divmod(D*y, U*y-D)
        if rem or z < y:
            continue
        solutions.append((x,y,z))
        for w in (x,y,z):
            for row, start, step in (("X",(p+t)//4,q), ("K",p*q*m,p*p*q)):
                j, rem = divmod(w-start, step)
                if j >= 0 and not rem:
                    candidates.add((row,w,j))
assert len(solutions) == 9
assert candidates == {("K",42899857,0), ("X",18908,1661), ("X",23833534,2166627)}
```

Trial division and Euler's criterion confirmed the negative primes 17, 16363, 2731034107 at the listed indices. Their complementary factors in $m+pj$ are 91, 256, 2 respectively. The three-prime exclusion costs 10 at length 127, with 119 actual survivors in the initial block. For comparison, excluding all primes in $[11,127)$ leaves 67 survivors there. None of those 67 can be a hit since the sole candidate in the block is $j=0$ with cofactor divisible by 17. The proposed switch from $j=59$ is valid since $163\mid150286$ and $X_{87}=652$, with $2521+2=29\cdot87$. This is a local obstruction to using the supply at the same offsets, outside the global failure hypotheses.
