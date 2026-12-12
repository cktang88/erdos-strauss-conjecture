# Independent check of the upper index change

December 12, 2026 UTC. I reviewed [Index.lean](../../ESC/Index.lean) and the [corrected note](../Index.md) at SHA-256 prefixes `3e5ce68c307f` and `8d67193e0a42`. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for both theorems.

**The change of index preserves existence and strictly lowers the index.** It applies to positive $t$-steps with $p<4g<2p$. Here $r+p=4g$, so $r<2g$ and $2c<t$. The condition $p\equiv1\pmod4$ makes $r\equiv3\pmod4$, excluding $c=0$. This exclusion matters. At $p=7,g=2,r=t=1,c=0,a=k=1$ the putative lower index would still be 2.

Writing $v=t-c$ and $G=dv$ for $d=g/a$, one gets $pt+1=4gv$ and $(k+1)t=a+v$. Thus $R=4G(k+1)-p$ satisfies $Rt=4Gv+1$, giving $0<R<4G$ because $t-v\ge1$ and $4G>1$. Also $t<2v\le2G$, and $k\ge1$ implies $p=4G(k+1)-R>4G$. These are the required bounds on both least residues and the lower modulus.

Conversely $v\mid G$ with $G>0$ gives $v>0$. The integer $k=(R+p)/(4G)-1$ is positive since $4G<p$. Use $a=(k+1)t-v$ and $g=aG/v$. Then $4gv=pt+1$, and $v<t\le2v-1$ gives $pv<4gv<2pv$ since $p>1$. This also gives $0<r=4g-p<4g$ and $0<t<4G<4g$. The ascent needs no congruence assumption on $p$. Both directions preserve $d$ and therefore the optional $d\ge11$ restriction. An ascending scan for the first hit may omit these upper $t$-steps because the corresponding direct hit has already occurred. A scan counting all labeled witnesses would lose entries.

## Computations

For each $p\equiv1\pmod4$ from 5 through 5,000, including composites, I enumerated every $0<2g<p$ coprime to $p$. Coprimality is necessary by $rt\equiv1\pmod{4g}$ and $r\equiv-p$. At upper indices I tested every $a\mid g$ with $a>c$ and $t\mid a-c$. At lower indices I tested direct divisibility and $t<2v$. The resulting sets of $(g,G,t,d,k)$ agreed per input, with 3,019 correspondences, 1,440 satisfying $d\ge11$, and maximum $k=312$.

I checked all five first-index rows independently by generating divisors of each square as products of divisors of the base. The successful rows matched, including the sole inverse success at $p=2494340809,i=5$ with $r=19$, $t=1837935347$, $a=7063$. I verified the upper and lower examples at $p=12721$ and the fixed Type I divisor 263 at $p=7257721$. The revised example at $6441481$ correctly has $(p+123)/676=9529$ and $(p+799)/676=9530$.

For context I refreshed [Dahan](https://arxiv.org/abs/2608.24035v2), [Pasky's joint factorization memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md) and [Hughes's fixed-shift project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984). The proof leaves the other lift direction and lower-index lifts open.
