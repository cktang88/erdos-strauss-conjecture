# Referee check of the numerator criterion

**Pass.** I replayed [Numerator.lean](../../ESC/Numerator.lean) at SHA-256 prefix `2a281a21a843` and printed the axioms of all eight theorems. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The search refinements below are on paper.

## Scope and logical direction

**criterion** allows any natural numerator $A$ coprime to the prime $p$. This includes $1,2,3$. Coprimality is essential to the statement as given. For instance $A=4p$ cannot have three positive unit fractions, yet $W=1,D=1,s=3p$ passes the test when $p=5$ since $15\mid45$.

The test $p+s=AW$, $DC=W^2$, $s\mid p^2+AD$ forces $W,s>0$ for $p>0$. In **read**, $\gcd(s,A)=1$ gives $s\mid pW+D$. The second congruence follows from
$$
(p^2+AD)C=pW+p^2C+sW.
$$
Thus $sy=pW+D$, $sz=pW+p^2C$ give the required positive denominators. This remains valid for $p\mid W$.

For **write**, choose a denominator $W$ divisible by $p$, which exists by coprimality and primality. Write $AW-p=pt$. Then $(ty-W)(tz-W)=W^2$ with positive factors. One factor is divisible by $p$. Use the other as $U$ to get $D=pU\mid W^2$. With $tY=W+U$ one has $p^2+AD=pt(AY-p)$. This proves the converse without any ordering assumption. It does not assert the test works at each denominator of a solution.

The only use of the solution hypothesis on the forward side of **larger_iff** is through **quick_or_tight**. Excluding **QuickII** gives **TightI**, whose negative coefficient supplies $q$ through [FreeRow.of_tight](../../ESC/FreeRow.lean). Mordell excludes $q<11$, and the negative sign excludes $q=p$. Then **prescribed** converts the divisor to a larger numerator. Conversely multiplying the denominators by $q$ suffices. The proof of **conjecture_iff** invokes the previously proved equivalence for **FreeRow**, never assumes one of its universal sides. There is no circularity. The universal existence obligation remains open.

## Absorb the entire common factor before searching for a prime

For any test, put $H=\gcd(D,C)$. Since $DC=W^2$,
$$
D=Hu^2,\qquad C=Ha^2,\qquad W=Hau,\qquad \gcd(a,u)=1.
$$
Indeed $H^2\mid W^2$ gives $H\mid W$, and the two coprime factors left after dividing by $H$ multiply to a square. The substitution
$$
(A,W,D)\longmapsto(AH,au,u^2)
$$
preserves both the label and the tested integer $p^2+AD$ exactly, including at singular labels. One must check coprimality again before applying **read** to the new numerator.

For a short solution at $A=4q$, $0<s<p$, set $Q=qH$. Then $p+s=4Qau$ is coprime to $s$ since $p$ is prime. The congruence is equivalent to $s\mid pa+u$ by cancelling $4Qu$, and multiplying by $4Qa$ gives $s\mid4Qa^2+1$ after cancelling $p$. Hence [typeI_sign](../../ESC/Remaining.lean) gives $J(Q,p)=-1$ at $p\equiv1\bmod4$. In particular $p\nmid Q$.

This permits choosing the prime last. Search coprime $a,u>0$ with a divisor $0<s<p$ of $pa+u$ in class $-p\bmod4au$. Put $Q=(p+s)/(4au)$. Any negative prime factor $q'$ of $Q$ gives a test at $A=4q'$ using $W=(Q/q')au$, $D=(Q/q')u^2$. The criterion is sufficient, and under failure of **QuickII** the short test from **TightI** makes it necessary. This recovers a search by coprime factors with no prime or character filter in the inner test. It does not force such a divisor.

## A fixed prime can require a nonsquare at every length

For any test read into $(W,y,z)$,
$$
D=sy-pW,\qquad Dz=pWy,\qquad Dz^2=pWyz.
$$
Consequently the square class of $D$ is determined by the unordered triple, including at labels divisible by $p$.

At $p=3361$ the least nonresidue is $q=11$. I enumerated [all sorted triples](../../scripts/least_supplier.py) for $44/3361$ using $77\le x\le229$ and the exact product test. There is just $(90,505,30551490)$. The product $pWyz$ equals $5\cdot30551490^2$ because $3361\cdot90\cdot505=5\cdot30551490$. Thus every possible $D$ has square class 5. The valid ordered pairs $(W,D)$ are
$$
(90,5),\quad (505,5),\quad (30551490,18300040020),\quad
(30551490,576168852605).
$$
This excludes a square divisor even at unrestricted length and also excludes simply taking the first admissible $W=77$. The short test has $H=5$, so absorbing it gives $Q=55$, $W=18$, $D=1$ and the primitive triple $(18,101,6110298)$ at numerator 220. This is a finite check outside Lean.
