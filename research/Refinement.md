# Binary splitting connects all equal-sum unit-fraction lists

A move replaces one unit fraction by two having the same sum, or reverses such a replacement. Denominators can repeat and lists may be reordered. **Any two nonempty lists with equal sum are connected by these moves.** This does not assume a denominator for a completed triple. Reaching a list of length three without being given one remains open.

## Explicit equal refinement

For all positive $n,r$, one copy of $1/n$ can be converted to $r$ copies of $1/(rn)$ with at most $2r-1$ live terms.

Use strong induction on $r$, starting with the empty sequence of moves at $r=1$. At $r=2k$, first refine to $k$ equal terms and halve each. At $r=2k+1$, refine to $2k$ equal terms. Process them in pairs using
$$
\frac1{2kn}=\frac1{rn}+\frac1{2krn}.
$$
After each pair merge the two smaller pieces to $1/(krn)$. After $k$ pairs there are $2k$ copies of $1/(rn)$ and $k$ copies of $1/(krn)$. Apply the reverse of the induction at $(rn,k)$ to those last $k$ pieces. The three stages peak at most at $4k-1$, $3k+1$ and $2k+(2k-1)$ terms. Indeed the intermediate count increases by one per completed pair, and by two during a pair.

Choose any common denominator $L$ for two lists with sum $S$. Apply the refinement to each $1/n$ with $r=L/n$. Both lists reach $LS$ copies of $1/L$. While processing one fraction the other terms account for $LS-r$ chips of size $1/L$ and hence at most $LS-r$ separate terms. The complete path peaks at most at $2LS-1$ terms. In particular no invariant of arbitrary binary splitting and merging can separate two lists of the same sum.

## Keeping the intermediates small

[Lean](../ESC/Refinement.lean) proves **complete** and **conjecture_iff** using just one reversible rule, with arbitrary positive $a,n$,
$$
\frac1{an}\ \longleftrightarrow\
\frac1{(a+1)n}+\frac1{a(a+1)n}.
$$
The case $a=1$ halves any term. The proof via **equalParts** first goes from one to $r-1$ identical terms, splits each one and runs the $r-1$ conversion backwards on the small pieces. This proves connectivity. Both estimates for the number of terms are on paper.

A more economical construction uses binary expansion. If both lists have length at most $s$ and $2^k\ge LS$, a path exists with at most
$$
1+\frac{k(k+1)}2+(s-1)(k+1)+ks
$$
simultaneous terms. This counts live fractions, with no claim of a fast search for the final list.

First, for $1\le r\le2^k$, expand $1/(2^k n)$ into one term $1/(2^{k-i}nr)$ per set bit $i$ of $r$. At $r=1$ do nothing. For even $r$ use the expansion at $(k-1,2n,r/2)$. For odd $r>1$ first expand for $r-1$ at the same $k,n$. At each set bit of $r-1$ apply the displayed rule with $a=r-1$ and scale $2^{k-i}n$. Keep the first term of each split and reverse the $r-1$ expansion at scale $nr$ on the rest. This adds exactly the bit-zero term. The largest number of live terms in this conversion is at most $1+k(k+1)/2$ by induction. The odd step reserves at most $k$ terms while running the even conversion, whose peak already includes its endpoint.

Now divide both lists' sums by $2^k$ by scaling every denominator by $2^k$. Expand each source term as above with $r=L/n$. Carry matching bits in pairs by reversing a halving. No carry goes beyond $k$ since the total number of base units is $LS\le2^k$. This gives the same binary expansion on both sides. The other $s-1$ terms use at most $(s-1)(k+1)$ slots. Finally to remove one factor of two in the scaling, halve all input terms, convert one half-list at a time, and merge equal output halves. At most $s$ extra slots are needed per level, including the initial splits and final merges.

The maximum number of terms may depend on the input and output. Neither construction finds an unknown endpoint of length three.

## Why varying the length matters

[Pasky, §2](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/DESCENT.md#2-simultaneous-counterexample-certified-exact-finite-computation) gives a stronger obstruction to searches with only four-term states, including pooling denominators from different states. Even the first attempt at the canonical seed has a parity problem. Put $k=(p+1)/2$ for a prime $p\equiv1\bmod8$ under full Type II exclusion. Every prime divisor of $k$ is $1\bmod4$. Otherwise for $q\mid k$ prime with $q\equiv3\bmod4$, put $b=(1+q)/4$ and $d=(p+1)/(4b-1)$ so $p+1=qd$, and
$$
\frac4p=\frac1{bd}+\frac1{pb}+\frac1{pbd}.
$$
For $h=k$ or $pk$, any splitting $2/h=1/x+1/y$ satisfies $(2x-h)(2y-h)=h^2$. Its factors are positive and $1\bmod4$, forcing $x,y$ odd. Consequently after splitting $2/k$ and $2/(pk)$ separately no two terms can merge to one, since their denominators have odd product and even sum.

As a control, longer sequences of two-for-two replacements can escape the first layer at $1201$. Each consecutive pair of rows preserves two entries and the reciprocal sum.
~~~
  601      601      721801   721801
  301   180901      721801   721801
  301   180901      541501  1082101
  301   138159     1082101  7322427
  306    16254     1082101  7322427
~~~
Now $1/16254+1/7322427=1/16218$. This control does not require global Type II exclusion.

## Literature

December 14, 00:14 UTC. [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) and [practical numbers](https://arxiv.org/abs/2612.01830v1) led the respective arXiv revision searches. [Adeel's update](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64) states partial results. [Di Vito](https://github.com/DiVitoTommaso/egyptian-fractions-depth/commit/175b2921309137a98f9bc0351b0752f479b43ae5) covers related numerators. The [AI catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/commit/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and [greedy notebook](https://github.com/top400/egyptian-fractions-project/commit/d6e7417b741dd5dd6f6f2ceb6605bd9f24a9e689) gave no length-three existence theorem. No external theorem enters the refinement. General search yielded a redirect or irrelevant results, OpenAlex 503 and Problem 242 403.
