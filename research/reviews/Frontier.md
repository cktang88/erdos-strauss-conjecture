# Independent review of the offset-dependent cutoff

**Pass.** I replayed [Frontier.lean](../../ESC/Frontier.lean) at SHA-256 prefix `e51d38c9c7cb` on Lean 4.36. The axiom checks for `Cut.small`, `box`, `need_iff` and `conjecture_iff` returned only `propext`, `Classical.choice` and `Quot.sound`.

## Exact scope

The stronger cutoff does exclude rows. At the Mordell prime $p=1009$, $t=27$ gives $K=7^2\cdot139$. All prime divisors pass the old bound, but $44\cdot35\cdot139^2=29754340>27488187=27p^2$. I verified $\neg\mathrm{Cut}(1009,27)$ in Lean.

The reverse implication in `need_iff` uses much more than the old cutoff. The two residues ensure $pt+1=4K$ exactly. At the same offset and with the same $D$, `Encounter.of_divisor` with the auxiliary factors both 1 constructs `Opposite`. This lemma requires neither factor to be prime. `Unitary.iff_opposite` uses both `Core` and $\neg\mathrm{First}$, and `Seven.small8` then uses the resulting primitive hit, Mordell residues and $t\ge19$. The divisor inequalities and the two branch conditions are preserved. The integer saving 8 is sharp in the [Mordell hit theorem](Seven.md). Optimality under the full Core restrictions is a separate question. The equivalence still leaves both existence obligations open.

## Testing Box

Every prime factor of $dav$ divides at least one of $d,a,v$, regardless of repeated factors. For $r\mid d$ one has $40r\le p$. For $r\mid av$ one has $176r^2\le16dv^2\le p^2$. Even the file's weaker common estimate $64r^2\le p^2$ suffices, since $64t-44(t+8)\ge28$. No solution congruence enters this proof.

I checked `Dedekind.Box 19681 11 27 13 929` in Lean. Here $K=132847$ and the divisor residues modulo 27 are exactly $\{1,7,8,11,13\}$. None have opposites. Thus the cutoff applies even to a box point whose entire row misses. A successful box still needs the additional condition $t\mid a+v$ for this pair.

### Further room in the rectangle alone

I checked the saving 57 in a scratch Lean proof with the same axioms. Since $pt+1=4dav$ forces $p$ odd, $176r^2<p^2$. Use $44(t+57)\le176t$.

On paper the optimal integer saving for the stated Box hypotheses and $t\ge19$ is **70**. For $r\mid d$ use $40r\le p$ as before. For $r\mid av$ it suffices to treat $r\le v$. The bound $16dv^2\le p^2$ suffices whenever $t\ge27$, or $t=23,d\ge12$, or $t=19,d\ge13$. At $t=19,d=11$ one has $p\equiv1\pmod4$ and $p\equiv4\pmod{11}$, which gives $J(11,p)=1$ by reciprocity, contradicting the sign. In the two remaining cases $t^2<da^2$ by squaring $pt<4dav$ and using the right edge. This gives $a\ge6$ for $(t,d)=(19,12)$ and $a\ge7$ for $(23,11)$. In each case $(4dav-1)^2>44t(t+70)v^2$ already at the minimum $a$ for every $v\ge1$.

For sharpness I verified the Box instance, prime factor and failure at 71 in scratch Lean. Take $(p,d,t,a,v)=(5477,11,23,7,409)$ with $r=409$ prime. Here $p$ is prime, $p\equiv1\pmod4$, $p\equiv-1\pmod{11}$, $pt+1=125972=4dav$, $770\le p$ and $16dv^2=29441456\le29997529=p^2$. The margins $tp^2-44(t+w)r^2$ at $w=70,71$ are $5429315,-1931049$. This point lies outside the six Mordell classes and does not satisfy the solution congruence. The paper refinement supplies no new existence result.
