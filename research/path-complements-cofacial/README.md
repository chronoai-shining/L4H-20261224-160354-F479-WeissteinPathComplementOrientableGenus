# Adding a path endpoint edge inside a cycle-complement face

A path complement is a cycle complement with one missing edge restored. The Lean theorem `PathFromCycle.Corners.minimum_from_cofacial_endpoints` proves the conjectured path-complement genus when an optimal cycle-complement rotation places the two endpoints of that edge on one face.

The proof chooses the two insertion corners independently. It adds the two directed arcs and maps every new face onto its old face label, so the face count cannot decrease. Euler integrality forces the new face count to have the opposite parity, so it increases by at least one. The excess of directed arcs over three times the face count is then at most five, which proves the genus is the Euler lower bound. This argument applies to every order at least nine satisfying the displayed rotation hypotheses.

## Replay

Use Lean 4.35.0 with Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` on `LEAN_PATH`. Run `./replay-cofacial.sh` with GitHub CLI access for the pinned public inputs. The script verifies their digests. It checks and replays the general theorem, then generates and checks the explicit path rotations. Supply one or more orders to replay a subset of the default examples.

The finite rotation inputs come from Alexander Metzger and Austin Ulrigg's fixed supplementary data. The generator finds an adjacent pair in the deleted cycle that lies on the same face, relabels to put it at the endpoints, and inserts the new edge. The generated Lean code uses AlyciaBHZ's existing certificate checker. The new transfer and generator were prepared in Codex (GPT-6) and are offered under CC BY 4.0. [Cycle face data](https://github.com/austinulrigg/kn-cn-genus/tree/0103f4b7a74fca0bb3c72246ebdb7246f6661ee7/faces) [Finite checker](https://github.com/lean4human/L4H-20261224-160354-F479-WeissteinPathComplementOrientableGenus/issues/2#issuecomment-8040296673)
