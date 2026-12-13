# Review of the scaled gap

**Pass.** I compiled [the source](../../ESC/DyadicSupport.lean) at SHA-256 prefix `180da91fcd80` with axiom queries for all ten theorems. The dependencies were subsets of `propext`, `Classical.choice`, and `Quot.sound`. The [note](../DyadicSupport.md) correctly separates the implication at any positive input from the conjecture equivalence under the exclusions. The strengthening below is on paper.

The positive gap is essential in **scale_iff**. With zero gap, natural subtraction can identify two unrelated negative displacements. With positive gap the balance identity applies at both scales whenever the equality holds. The modular condition in **quotient** identifies a unique carry since the sum of the two residues plus one lies in $[1,2g-1]$. At $g=2$ it says the two quotient bits are unequal. A failure at one level precludes later divisibility by a multiple of that level for the original gap.

## Exact inverse on the same pair

For every prime $p\equiv1\bmod4$, irrespective of Type II or Mordell hypotheses, fix positive $a,b$. The positive scales satisfying
$$
C(ga,gb)>0,\qquad 4C(ga,gb)\mid g^2
$$
are exactly the following.

* If $a,b$ fail the [original match](../RemainderPair.md), there are none.
* Otherwise set $u=C(a,b)$ and $d=Z(a,b)/(4u)$. The scales are $g=4uk$ for all $k\mid d$. Only $k=1$ gives the square equality.

Indeed **extract** obtains $C(ga,gb)=gu$, $g=4uk$, $d=kZ(ga,gb)$ with $u,k,d>0$ and
$$
4udab=p(a+b)+u .
$$
If $u=pv$, then $4vdab=a+b+v\le3vab$, impossible. Therefore $u\mid a+b$ by primality, and $m=(a+b)/u$ satisfies $pm+1=4dab$, so $m\equiv3\bmod4$. In particular $u<a+b$. Now set
$$
T=(p\bmod a)b+(p\bmod b)a+u .
$$
The remainder bounds give $0<T\le2ab-a-b+u<2ab$. The equation above makes $T$ divisible by $ab$, so $T=ab$. This proves $C(a,b)=u$ and $Z(a,b)=4ud$. Conversely for any $k\mid d$, **scale_iff** gives $C(ga,gb)=gu$ since $g\mid Z(a,b)$. This proves the claimed list. In particular the square construction is a bijection at the level of ordered witnesses and can only succeed on an original matched pair.

Primality matters in this argument. With $p=21$, $a=1,b=4,g=28$, one has $C(28,112)=196=g^2/4$ but $C(1,4)=3$ and $Z(1,4)=27$. This does not affect the unconditional **extract** implication to solvability.

## Strip checks

The same inverse proves that for these primes an exact square hit necessarily uses $g=4u$ and $4u\mid a+b+u$, so the strip sum restriction loses no hit. Expanding the two Euclidean divisions gives the displacement shown in the note. Its slope for one step at fixed $Z$ is $-(S-2a-1)Z$ with $a+1\le S/2$. At 2521 I obtained $R=3,230,444$ and displacements $-1,0,1$ in the listed order. For $S=38,u=2$, I got $R=2870,1550$ at $a=16,17$, with $Z=34$ at both and displacements $7,-163$. Thus an argument based on crossing zero still needs control of the step.
