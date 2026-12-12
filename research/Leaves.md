# One remaining implication

[Lean proof](../ESC/Leaves.lean) · [Review](reviews/Leaves.md) · [Short pairs](Pointwise.md) · [Negative prime tests](Negative.md)

Theorem `ESC.Leaves.conjecture_iff_remaining` proves that Erdős–Straus is equivalent to the statement below. The implication itself is open.

1. Restrict to a prime $p$ passing the [first four offset filters](../ESC/Fifteen.lean) and the [divisor-count conditions](../ESC/Focus.lean), for which both the [Type II search](Remaining.md) and [unit family](One.md) fail. These five hypotheses form `Core p`. No such prime is known here.
2. Look for $t,a,d$ with
   $$d\ge11,\quad (d/p)=-1,\quad a>1,\quad 2ad<p,\quad t\equiv3\pmod4,\quad t^2\le4da^2,\quad t\mid4da^2+1.$$
   The symbol is the Legendre symbol. The integer $d$ may be composite. These conditions imply $dt^2<p^2$.
3. If **no** such triple has $19\le t$ and $4da\mid p+t$, prove that **some** such triple has $4da\mid pt+1$. The quantifiers range independently over the two searches.

## Why ordering helps

From a short pair, $sv=ap+u$ and $p+s=4uad$. The case $a=1$ gives a unit hit. For $a>1$, the proof of `linked` obtains
$$se=4da^2+1,\qquad 4da\mid p+s,\qquad 4da\mid pe+1.$$
A negative prime dividing $d$ would divide both affine numerators at the same offset if $s=e$. [DistinctRows.shared](../ESC/DistinctRows.lean) would give Type II. Thus $t=\min(s,e)$ is strictly smaller than its partner. Only $s$ automatically has the lower bound 19.

Conversely either test gives its partner by exact division. The reciprocal test recovers the fixed divisibility by [cancelling the shorter offset](../ESC/Link.lean) modulo $4da$. The [inverse construction](../ESC/Inverse.lean) then gives a solution. The tests can both succeed at one input with different triples.

## Boundary still to integrate

For a reciprocal witness with $t<19$, take a negative prime factor $q$ of $d$. By [SmallK.exceptional](../ESC/SmallK.lean) only $t=11$ with $q\equiv2,6\pmod{11}$ survives. The theorem `joint_five` excludes these residues if $p\equiv4\pmod5$. The [review](reviews/Leaves.md) gives the additional paper restriction $a\equiv2,4,7,9\pmod{11}$. The constituent Lean theorems are checked separately. Packaging these restrictions into the global implication and forcing a witness in the remaining range are outstanding.
