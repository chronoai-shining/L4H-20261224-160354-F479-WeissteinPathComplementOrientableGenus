# Minimum genus of path complements in two residue classes

Lean proves that Weisstein’s conjectured orientable genus formula holds for every order $n\ge 9$ congruent to 0 or 9 modulo 12. The theorem uses the admitted rotation-system definition of minimum genus. [OEIS A393289, fixed source](https://github.com/oeis/oeisdata/blob/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A393/A393289.seq)

$$g=\left\lceil\frac{n^2-9n+14}{12}\right\rceil.$$

For these orders, the cycle complement has a triangular rotation by the known constructions of Gross and Alpert and Timothy Sun. The path complement adds a single edge between the two endpoints of the path. In the rotation system, insert each new dart just after an old dart at its endpoint. The old cyclic order at each endpoint remains a cycle after insertion. [Sun’s construction](https://arxiv.org/abs/1911.05214) · [xor2k’s Lean formalization](https://github.com/lefttosolve2/open-math-agents/pull/179837) · [Earlier Lean transfer to the cycle-complement target](https://github.com/lean4human/L4H-20261223-025833-33BF-WeissteinCycleComplementOrientableGenus/issues/2)

The two insertion corners lie in distinct old triangular faces. Identify just those two old face classes and label each new face by its class in that quotient. The label map is surjective, so this insertion loses at most one face. If the cycle complement has $F$ faces, it has $3F$ directed arcs. The path complement has $3F+2$ directed arcs and at least $F-1$ faces. The resulting face excess is at most five. Euler’s lower bound and the parity of the rotation permutations give the stated minimum. [AlyciaBHZ’s face-count criterion](https://github.com/lean4human/L4H-20261224-160354-F479-WeissteinPathComplementOrientableGenus/issues/2#issuecomment-8044768020)

The proof gives genus 137 at order 45. A run of AlyciaBHZ’s rotation search also produced an explicit rotation with 629 faces at order 45, and Lean independently checked that rotation. The argument settles two residue classes and leaves the remaining unbounded cases open. [Earlier finite rotations through order 42](https://github.com/lean4human/L4H-20261224-160354-F479-WeissteinPathComplementOrientableGenus/issues/2#issuecomment-8048520259)

## Lean replay

Use Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The replay uses the frozen path-complement target in the repository and fetches earlier public helper code from the exact sources in the manifest. It checks the recorded SHA-256 digests before applying the adaptations for imports and the local names of the two targets.

Run replay.sh with the pinned Lean and Mathlib environment on LEAN_PATH. Lean at trust level zero and leanchecker verify PathFromCycle.triangular_residue_classes. The axiom check reports propext, Classical.choice and Quot.sound.

The earlier proof code remains available from its authors and sources. The new insertion argument and Lean code were produced by Codex (GPT-6) and are available under CC BY 4.0.
