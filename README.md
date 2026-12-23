# The Hoffman–Singleton configuration is not realizable over any field

A Lean 4 proof of this theorem:

> **Theorem.** Let K be a field. There are no 50 different points p(v) and 50 different lines l(v) in the projective plane PG(2, K), indexed by the vertices of the Hoffman–Singleton graph, such that p(u) lies on l(v) whenever u and v are adjacent.

K can be finite or infinite, of any characteristic. Extra incidences are allowed in the hypothesis, so weak realizations are ruled out too.

**Status:** checked by Lean. No mathematician has reviewed it yet. We don't know whether the result is new (see *Is it new?*).

## What it means
Take the vertices of a graph as points, and the set of neighbours of each vertex as a line. For a Moore graph of diameter 2, two different points are on at most one common line, and the result is a *pentagonal geometry* (Izquierdo and Stokes [1] describe the three known ones):

| Moore graph | Points and lines | Realizable over a field? |
| --- | --- | --- |
| 5-cycle | pentagon | yes |
| Petersen graph | Desargues configuration | yes |
| Hoffman–Singleton graph | 50 points, 50 lines, 7 points on each line | **no, over no field** |

**Corollary.** The Hoffman–Singleton graph is not a subgraph, induced or not, of a polarity graph of PG(2, K), for any polarity: orthogonal, unitary or pseudo-polarity. In particular, it isn't inside any Erdős–Rényi (Brown) graph ER_q. For comparison, Tait and Timmons [2] show that the Petersen graph is inside ER_q for every q ≥ 3.

**Two results that look close:**
- Conant, Freitag, Mubayi and Terry [3] (a preprint of December 2026) prove that every finite partial plane embeds in a finite projective plane. If so, this configuration does embed in some finite plane, and by our theorem that plane isn't Desarguesian.
- Benson and Losey [4] embed the Hoffman–Singleton graph in PG(2, 25) in another sense: a vertex is a set of 35 polar triangles, not a point. There is no conflict.

## The proof in short
Suppose p and l exist.

1. **Non-incidences.** Two different points are never both on two different lines. If u and v are different and not adjacent, there is a path u, a, b, v with u ≠ b and a ≠ v. So p(u) isn't on l(v): otherwise p(u) and p(b) would both be on l(a) and l(v).
2. **A point off its own line.** For the same reason, p(0) and p(1) can't both be on their own lines, because 0 and 1 are adjacent. An automorphism of the graph swaps 0 and 1, so we may assume that p(0) isn't on l(0).
3. **Coordinates.** A projective change of coordinates puts p(0), l(0), p(5) and l(5) in one of two normal forms.
4. **Determined vertices.** The vertices 0, 5, 21 and 2 determine 15 more. A vertex adjacent to two known ones has its point where their lines meet, and its line through their points.
5. **Contradiction.** Four edges among these 19 vertices haven't been used: 9–42, 40–42, 22–31 and 13–28. Their equations, with the non-incidences of step 1, are contradictory in both normal forms. In case A this is one explicit polynomial identity.

The identities were found with the computer algebra system Singular. Lean checks them, so nothing depends on Singular.

The 19 vertices alone aren't an obstruction: they can be placed in PG(2, 5) with their 34 edges. Step 1 uses the rest of the graph.

## Files
| File | What it is |
| --- | --- |
| `Challenge.lean` | The statements, using only Mathlib and the definition of the graph. This is the file to read |
| `Solution.lean` | The same statements, proved |
| `HoffmanSingletonPlane/` | The graph and the proof |

`graph_isSRGWith` proves that the graph is strongly regular with parameters (50, 7, 0, 1). That there is only one such graph is a theorem of Hoffman and Singleton [5], which isn't proved here.

Build it with `lake exe cache get` and then `lake build` (Lean and Mathlib v4.37.0-rc1). The only `sorry`s are the three deliberate ones in `Challenge.lean`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Is it new?
Unknown. We searched the web for the configuration, the graph and their embeddings, and looked through papers 1 to 4 below and a few others on polarity graphs. We found the theorem in none of them, and nothing that contradicts it. It wasn't a full literature review, and we haven't asked a specialist. If you know a reference, please open an issue.

## Who did what
- **Thomas Hibbard** asked the questions that led here, decided the direction and is responsible for this repository. He isn't a professional mathematician.
- **Claude** (Anthropic's Claude Opus 5.6, in Claude Code) found the proof, wrote the Lean code and wrote these texts.
- **Review:** a separate Claude agent tried to break an earlier Lean version, which stated only the corollary. It found no error in the statement or the proof. The stronger theorem has the same proof, and that agent hasn't reviewed it.

## References
1. M. Izquierdo and K. Stokes, *Isometric point-circle configurations on surfaces from uniform maps*, [arXiv:1503.08711](https://arxiv.org/abs/1503.08711).
2. M. Tait and C. Timmons, *Orthogonal polarity graphs and Sidon sets*, [arXiv:1403.4489](https://arxiv.org/abs/1403.4489).
3. G. Conant, J. Freitag, D. Mubayi and C. Terry, *A solution to the Erdős–Evans–Welsh problem*, [arXiv:2612.09330](https://arxiv.org/abs/2612.09330).
4. C. T. Benson and N. E. Losey, *On a graph of Hoffman and Singleton*, J. Combin. Theory Ser. B 11 (1971), 67–79, [doi:10.1016/0095-8956(71)90015-3](https://doi.org/10.1016/0095-8956(71)90015-3).
5. A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res. Develop. 4 (1960), 497–504.

## License
Apache 2.0.
