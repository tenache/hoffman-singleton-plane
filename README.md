# Moore graphs of diameter 2 and Desarguesian planes

A Lean 4 proof of this theorem:

> **Theorem.** Let G be a Moore graph of diameter 2 and degree k ≥ 10, or the Hoffman–Singleton graph (degree 7). Let K be a division ring. There are no different points p(v) and different lines l(v) in the projective plane PG(2, K), one of each for every vertex v, such that p(u) lies on l(v) whenever u and v are adjacent.

Hoffman and Singleton [1] proved that a Moore graph of diameter 2 has degree 2, 3, 7 or 57, with only one graph for each of 2, 3 and 7. So the theorem covers every Moore graph of diameter 2 except the 5-cycle and the Petersen graph. **It doesn't say whether a Moore graph of degree 57 exists.** That is an open problem; the theorem says that such a graph would not be realizable either.

**Status:** checked by Lean. No mathematician has reviewed it yet. We don't know whether the result is new (see *Is it new?*).

## What it means
Take the vertices of a graph as points, and the neighbours of each vertex as a line. For a Moore graph of diameter 2 this is a *pentagonal geometry* (Ball, Bamberg, Devillers and Stokes [2]).

| Moore graph | Points and lines | Realizable in a Desarguesian plane? |
| --- | --- | --- |
| 5-cycle | pentagon | in some |
| Petersen graph | Desargues configuration | in some |
| Hoffman–Singleton graph | 50 points, 50 lines, 7 points on each line | **in none** |
| Degree 57, if there is one | 3250 points, 3250 lines, 57 points on each line | **in none** |

Extra incidences are allowed in the hypothesis, so weak realizations are ruled out too.

**Corollary.** None of the graphs in the theorem is a subgraph, induced or not, of a polarity graph of PG(2, K). In particular, none is inside an Erdős–Rényi (Brown) graph ER_q. For comparison, Tait and Timmons [3] show that the Petersen graph is inside ER_q for every q ≥ 3.

## The proof in short
Both parts use Desargues's theorem. Suppose p and l exist.

**First step.** Two different points are never both on two different lines. If u ≠ v are not adjacent, there is a path u, a, b, v with u ≠ b and a ≠ v, so p(u) is not on l(v).

**Degree 7.** The graph contains a Desargues configuration with one incidence missing. Desargues's theorem puts p(0) on l(15), but 0 and 15 are different and not adjacent.

**Degree 10 or more.** We don't have the graph, so the proof uses only its parameters.
1. Choose adjacent vertices z₂ and z₃, neither with its point on its own line. By the first step, no other point p(q) is on the line through p(z₂) and p(z₃). Call this line the axis.
2. Choose three triangles in perspective from one point p(c), each with one side through p(z₂) and one through p(z₃). There is room to choose them when k ≥ 10.
3. The three third sides belong to three different vertices. Two of these are not adjacent, because there are no triangles in the graph. So they have a common neighbour q, and their lines meet at p(q).
4. By Desargues's theorem, p(q) is on the axis. That contradicts step 1.

## Files
| File | What it is |
| --- | --- |
| `Challenge.lean` | The statements, using only Mathlib and the definition of the Hoffman–Singleton graph. This is the file to read |
| `Solution.lean` | The same statements, proved |
| `MoorePlane/` | Desargues's theorem in the form we need, and the two proofs |

A Moore graph of diameter 2 and degree k is stated as a strongly regular graph with parameters (n, k, 0, 1). `hoffmanSingleton_isSRGWith` proves that our graph has parameters (50, 7, 0, 1). The theorem of Hoffman and Singleton [1] is neither used nor proved here.

Build it with `lake exe cache get` and then `lake build` (Lean and Mathlib v4.37.0-rc1). The only `sorry`s are the deliberate ones in `Challenge.lean`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Is it new?
Unknown. What we found:
- **Over the complex numbers, it was already known.** Aceto, McCoy and Park [4] state that an (n_k) configuration of points and lines in the complex plane, with k ≥ 5, has n ≥ 3k²/2 − 3k + 3. They prove it with Hirzebruch's inequality. That rules out 50 points for k = 7 and 3250 for k = 57. It also covers every field of characteristic 0.
- **Positive characteristic and division rings:** we found no earlier statement.
- Ball, Bamberg, Devillers and Stokes [2] write that, apart from the Desargues configuration, they "have not considered the embeddability of pentagonal geometries in some projective or affine space".
- Conant, Freitag, Mubayi and Terry [5] (a preprint) prove that every finite partial plane embeds in a finite projective plane. If so, these geometries do embed in some finite plane, and by our theorem that plane isn't Desarguesian.
- Benson and Losey [6] embed the Hoffman–Singleton graph in PG(2, 25) in another sense: its vertices are not points of the plane. There is no conflict.

This was a web search, not a full literature review, and we haven't asked a specialist. If you know a reference, please open an issue.

## Who did what
- **Thomas Hibbard** asked the questions that led here, decided the direction and is responsible for this repository. He isn't a professional mathematician.
- **Claude** (Anthropic's Claude Opus 5.6, in Claude Code) found the proofs, wrote the Lean code and wrote these texts. The proof for degree 7 was found by a second Claude agent while reviewing an earlier, longer one. The proof for degree 10 or more grew out of it.

## References
1. A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res. Develop. 4 (1960), 497–504.
2. S. Ball, J. Bamberg, A. Devillers and K. Stokes, *An alternative way to generalise the pentagon*, J. Combin. Des. 21 (2013), 163–179, [doi:10.1002/jcd.21325](https://doi.org/10.1002/jcd.21325).
3. M. Tait and C. Timmons, *Orthogonal polarity graphs and Sidon sets*, [arXiv:1403.4489](https://arxiv.org/abs/1403.4489).
4. P. Aceto, D. McCoy and J. Park, *Smooth realizations of line configurations*, [arXiv:2607.09439](https://arxiv.org/abs/2607.09439), Proposition A.1.
5. G. Conant, J. Freitag, D. Mubayi and C. Terry, *A solution to the Erdős–Evans–Welsh problem*, [arXiv:2612.09330](https://arxiv.org/abs/2612.09330).
6. C. T. Benson and N. E. Losey, *On a graph of Hoffman and Singleton*, J. Combin. Theory Ser. B 11 (1971), 67–79, [doi:10.1016/0095-8956(71)90015-3](https://doi.org/10.1016/0095-8956(71)90015-3).

## License
Apache 2.0.
