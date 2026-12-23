module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Hoffman–Singleton configuration is not realizable over any field

The **neighbourhood geometry** of the Hoffman–Singleton graph has the 50 vertices as points and
the 50 neighbourhoods `N(v)` as lines. It is a symmetric configuration `(50₇)`: 7 points on every
line, 7 lines through every point, and two different points on at most one common line.

The main theorem says that it cannot be drawn with points and lines of the projective plane
`PG(2, K)`, for any field `K`. Extra incidences are allowed in the hypothesis, so this rules out
weak realizations as well as strict ones.

The same construction gives the pentagon for the 5-cycle, and the Desargues configuration for the
Petersen graph.
-/

@[expose] public section

namespace HoffmanSingletonPlane

open Module
open scoped LinearAlgebra.Projectivization

/-- Robertson's description of the Hoffman–Singleton graph. The vertices `0, …, 24` are five
pentagons `P₀, …, P₄` and `25, …, 49` are five pentagrams `Q₀, …, Q₄`, with five vertices each, in
order. Vertex `j` of a pentagon is joined to `j ± 1`, vertex `j` of a pentagram to `j ± 2`, and
vertex `j` of `P_a` to vertex `a * b + j` of `Q_b`. All of this is modulo 5. -/
def adj (u v : Fin 50) : Bool :=
  let a := u.val; let b := v.val
  if a < 25 then
    if b < 25 then a / 5 == b / 5 && ((a + 1) % 5 == b % 5 || (b + 1) % 5 == a % 5)
    else ((a / 5) * ((b - 25) / 5) + a % 5) % 5 == b % 5
  else
    if b < 25 then ((b / 5) * ((a - 25) / 5) + b % 5) % 5 == a % 5
    else a / 5 == b / 5 && ((a + 2) % 5 == b % 5 || (b + 2) % 5 == a % 5)

/-- The Hoffman–Singleton graph, on the vertices `0, …, 49`. -/
def graph : SimpleGraph (Fin 50) where
  Adj u v := adj u v = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj := fun u v => decEq (adj u v) true

/-- `graph` is strongly regular with parameters `(50, 7, 0, 1)`. By a theorem of Hoffman and
Singleton (1960), not used or proved here, it is the only such graph. -/
theorem graph_isSRGWith : graph.IsSRGWith 50 7 0 1 := by
  sorry

/-- **Main theorem.** Let `K` be a field. There are no 50 different points `p v` and 50 different
lines `l v` of `PG(2, K)` such that `p u` lies on `l v` whenever `u` and `v` are adjacent in the
Hoffman–Singleton graph. A line of `PG(2, K)` is a 2-dimensional subspace of `K³`. -/
theorem not_realizable (K : Type*) [Field K] :
    ¬ ∃ (p : Fin 50 → ℙ K (Fin 3 → K)) (l : Fin 50 → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, graph.Adj u v → (p u).submodule ≤ l v := by
  sorry

/-- **Corollary.** The Hoffman–Singleton graph is not a subgraph, induced or not, of a polarity
graph of `PG(2, K)`. Here `π` is any injective map from points to lines with
`x ∈ π y ↔ y ∈ π x`, so every polarity is covered (orthogonal, unitary, or pseudo-polarity), and
`G` is any graph on the points in which adjacent points `x`, `y` satisfy `x ∈ π y`. -/
theorem not_in_polarity_graph (K : Type*) [Field K]
    (π : ℙ K (Fin 3 → K) → Submodule K (Fin 3 → K)) (hinj : Function.Injective π)
    (hdim : ∀ x, finrank K (π x) = 2)
    (_hsymm : ∀ x y, x.submodule ≤ π y ↔ y.submodule ≤ π x)
    (G : SimpleGraph (ℙ K (Fin 3 → K))) (hG : ∀ x y, G.Adj x y → x.submodule ≤ π y) :
    ¬ graph.IsContained G := by
  sorry

end HoffmanSingletonPlane
