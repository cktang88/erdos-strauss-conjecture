# Erdős–Straus in Lean

The goal is to prove or disprove that for every integer $n\ge2$ there are positive integers $x,y,z$ with

$$\frac4n=\frac1x+\frac1y+\frac1z.$$

**Open.** The [project state](STATE.md) and [work queue](WORKQUEUE.md) track the current attempts. We also study the [Erdős 242 statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), which asks for $x<y<z$ when $n>2$.

Build with Lean 4 and Mathlib pinned by `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

[Basic.lean](ESC/Basic.lean) defines the positive-integer equation after clearing denominators, the strict variant and the six remaining Mordell classes. An imported result must be checked at its precise hypotheses. In particular, [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952#issuecomment-5468581229) identifies the unresolved divisor-existence assumption in a proposed proof.
