# Review of the G7 square classes

December 12, 2026 UTC. Independent internal review of [UnitSquare.lean](../../ESC/UnitSquare.lean) and the bound in [PairBound.lean](../../ESC/PairBound.lean). The local equivalence has the correct hypotheses and constant. It gives no unconditional solution on these classes.

## Exactly which classes are excluded?

On refresh, the head of Adeel-19U's repository was still `6c7e053153ba8e71600b82f01b77ad9830844cfa`. I read the [challenge](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/Challenge.lean#L158) and the [corresponding theorem](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/ErdosStraus.lean#L147) as source. I did not rebuild the external repository.

For $m=892371480$, the external hypothesis `hsq` is exactly the negation of `UnitSquare n m`. A separate hypothesis excludes an explicit list. Factoring gives

$$m=8\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23.$$

A unit square is 1 modulo 8 and a nonzero square modulo every odd prime factor. The Chinese remainder theorem also proves sufficiency. These choices give $1\cdot1\cdot2\cdot3\cdot5\cdot6\cdot8\cdot9\cdot11=142560$ classes. I parsed both lists and checked that each has 2723 distinct residues, none a unit square. Thus the G7 theorem excludes **145283** classes in all. The [reported 147348](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/README.md#L70) precede the final split. The local result addresses the unit-square part only.

## Constant and logical scope

The modulus contains every prime below 29. For $p\equiv1\pmod8$, reciprocity transfers the square condition to $J(q,p)=1$ for each such odd prime $q$. The supplement at 2 and multiplicativity give $J(d,p)=1$ for every $1\le d<29$, with no squarefree assumption. A normalized Type I witness from the local pair theorem has $4uad=s+p$ with $J(d,p)=-1$. Therefore $d\ge29$ and $58ua\le2dua<p$. The forward implication retains primality, `ThirdResidual`, failure of `QuickII` and the unit-square condition. The reverse constructs a solution directly. Lean 4.36.0 rechecked `ESC.UnitSquare.small_symbol` and `ESC.sol_iff_g7_pair` with only `propext`, `Classical.choice` and `Quot.sound`.

The symbol conclusion alone stops at 29. The residual prime $87481$ is a unit square modulo $m$, yet it is 17 modulo 29 and $17^{14}\equiv-1\pmod{29}$. It passes the dual row at $i=8,r=8$, so this does not test the stronger hypothesis of full Type II failure.

## Independent finite check

I sieved primes below $10^7$, tested local square membership by enumerating residue squares at the nine coprime factors, then tested both completion alternatives at offsets 3, 7 and 11. For the divisor tests I trial-factored the base and generated every exponent through twice its valuation. Of **458** primes in the unit-square classes, **168** passed `ThirdResidual`. Six further residual primes occur in the explicit list of 2723 classes.

For all 168, the two Type II rows together succeeded. The maximum first index was 27 at $8803369$. In the fixed row $x=2200869$ is divisible by 11, so $121\mid x^2$ and $x+121=107\cdot20570$. Thus none of these finite checks supplies the missing failure hypothesis.
