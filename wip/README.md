# Work in progress (23 December 2026)
Not reviewed yet, except by Lean.

- `General.lean`: no strongly regular graph with parameters (n, k, 0, 1) and k ≥ 10 is realizable in a projective plane over a division ring. That includes the missing Moore graph of degree 57, if it exists. `Gen.general` is the version without a finite graph. Check it from the main folder: `lake env lean wip/General.lean`.
- `ReviewerShortProof.lean`: the 50, by Desargues's theorem alone. Found by the adversarial reviewer (a separate Claude agent) in round 1.
- `broken.py`: looks for a Desargues figure in which the last incidence is forbidden. Found in the 50, the 42 and the 40; not in the 36, the 35 or the 28.
- `fit.py`: the same question with Singular, one characteristic at a time (needs Linux). The 40: impossible in characteristics 0, 2, 3, 5, 7, 11, 13. The 42: impossible in 2, 3, 5, 7, 11, 13 (characteristic 0 only half finished). The 36: too slow.

**Idea of the general proof.** Take two friends z2, z3, neither on their own line, and three triangles in perspective from one point whose sides pass through z2 and z3. Desargues puts the meeting points of the third sides on the line z2z3. Two of the three third sides must be strangers (there are no triangles), so their meeting point is a person on the line z2z3. That is impossible.
