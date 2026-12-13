# Forcing a change of parity with a shared norm divisor

[Lean file](../ESC/ParityMove.lean). All seven theorems check using only a subset of `propext`, `Classical.choice`, `Quot.sound`. The infinite family and the numerical counterexample below are separate paper arguments.

## A sufficient condition on a failed row

Write the row at multiplier d and index r as

    N = p² + 4dr²,   M = 4dr,   hit iff some s | N satisfies M | s+p.

Assume p prime, p ≡ 1 mod 12, d,r positive odd, 3 coprime to d and Jacobi (d|p) = −1. Suppose

    p = 4dr + h,    h > 0,    (16d+1)h² + 2h < p.

This row must miss. By `NormSwitch.short` a hit would give 0 < s < p with s + p divisible by p − h. Since 3h < p the only possibility is s = p − 2h. But then 4dN reduces to (16d+1)h² modulo s, strictly between zero and s. This proves `miss`.

Take any H dividing N with r² ≡ 3 mod H, for example gcd(N, |r² − 3|). Define two finite sets of residues modulo 4d

    B = {x : 0 ≤ x < 4d, x ≡ 3 mod 4, (d|x) = −1}
    S = {s mod 4d : s divides H, s ≡ 3 mod 4}.

**If |S| ≥ |B|, the row at multiplier 3d and index 1 must hit.** This uses only the old factors and an untargeted count of distinct residues. It does not require factoring the quotient (p² + 12d)/H.

Indeed S ⊆ B since 4dr² ≡ −p² mod s forces (d|s) = −1 by coprimality. Hence S = B. The residue −p mod 4d belongs to B by Jacobi reciprocity, giving s | H with 4d | s + p. We have s | p² + 12d and 3 ∤ s. Now (3|s) = 1 because r² ≡ 3 mod s. As s ≡ 3 mod 4, reciprocity forces s ≡ −1 mod 3. Consequently 12d | s + p.

This last argument (`move`) needs neither the defect inequality nor the old miss. It suffices to have p ≡ 1 mod 12, d positive, 3 coprime to d, (d|p) = −1 and p coprime to 4dr, together with the H conditions. Under `Leaves.Core p` and `¬ Leaves.First p`, `ordered` converts the resulting divisor to a compatible ordered coprime pair `∃ t, Unitary.HitAt p t`. Under the stronger small-defect hypotheses, `flip` certifies an actual change of the `AllParity.kept` cardinality from even to odd, with parameters (4,dr,r) and (4,3d,1).

## Unbounded realizations

For **every prime d ≥ 11**, infinitely many primes p ≡ 1 mod 840 satisfy the small-defect hypotheses and the full count. The following construction uses ordinary Dirichlet and simple-root Hensel lifting.

Choose a primitive root g modulo d. By CRT and Dirichlet take a prime L ≡ 11 mod 12 satisfying

* L ≡ g mod d if d ≡ 1 mod 4,
* L ≡ g² mod d if d ≡ 3 mod 4.

Then (3|L) = 1 and (d|L) = −1 by reciprocity, so −12d and 3 are nonzero squares modulo L. Set H = L^(d−2). The (d−1)/2 odd powers L, L³, …, L^(d−2) give exactly B modulo 4d. In the first case they range over the nonsquares modulo d. In the second case the order of g² is odd and the odd exponents exhaust the squares. In both cases each residue modulo d has a unique lift ≡ 3 mod 4 modulo 4d, and reciprocity gives the asserted Jacobi sign.

Lift roots P² ≡ −12d, R² ≡ 3 modulo H. Fix a positive h by CRT with

    h ≡ 1−4d mod 8,    h ≡ g mod d,   h ≡ P−4dR mod H.

Again by Dirichlet take any sufficiently large prime

    p ≡ 1 mod 840,     p ≡ g mod d,   p ≡ P mod H.

These moduli are pairwise coprime. The sign (d|p) is −1, the index r = (p−h)/(4d) is a positive odd integer with r ≡ R mod H, and H divides N. The defect inequality holds eventually since h is fixed. Thus the old row misses and the new row hits for unbounded d and r. For instance d = 11, g = 6 and L = 47 work.

Each fixed choice gives a progression. This construction imposes no guarantee that those primes survive the earlier exclusions. It does not establish the full count at a surviving prime. There is also a cost to this method. Since gcd(N, |r²−3|) = gcd(p²+12d, |r²−3|), the shared factor still reflects divisibility of the new norm.

## Why a common factor alone fails

Take p = 1,407,841, d = 11, h = 61, r = 31,995. All the small-defect conditions hold, p ≡ 1 mod 840, and the maximal H is 47, itself 3 mod 4. Yet

    p² + 132 = 7 · 23 · 47 · 421 · 622159.

All factors and p are prime by trial division. The 32 divisor products reduce modulo 132 to

    1, 7, 19, 23, 25, 29, 37, 41, 43, 47, 59, 65, 79, 97, 101, 119.

The target 71 is absent. Thus even sharing a factor in the correct mod-4 class with a forced miss leaves a genuine residue obstruction.

## Sources checked

The transfer builds on this project's [norm criterion](../ESC/NormDivisor.lean), [short divisor lemma](../ESC/NormSwitch.lean) and [parity identity](../ESC/AllParity.lean). The live comparison included [Adeel's Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a) including Brief 81, [Pasky's research](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Dahan's composite witness sieve](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271), [Trybushnyi](https://arxiv.org/abs/2611.14167v2), [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb), [OpenAI Math PR 8](https://github.com/openai/math/pull/8) and [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952). No external proof claim is assumed.
