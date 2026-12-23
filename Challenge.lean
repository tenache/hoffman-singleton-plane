module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Moore graphs of diameter 2 and Desarguesian planes

The **neighbourhood geometry** of a graph has the vertices as points and the neighbourhoods `N(v)` as
lines. For a Moore graph of diameter 2, two different points are on at most one common line. The 5-cycle
gives the pentagon and the Petersen graph gives the Desargues configuration, and both can be drawn in
projective planes.

The theorems below say that no other Moore graph of diameter 2 can, over any division ring: neither the
Hoffman–Singleton graph (degree 7) nor a graph of degree 57, if there is one. Extra incidences are allowed,
so weak realizations are ruled out as well as strict ones.
-/

@[expose] public section

namespace MoorePlane

open Module
open scoped LinearAlgebra.Projectivization

/-- Robertson's pentagon–pentagram description of the Hoffman–Singleton graph. The vertices `0, …, 24` are five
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

/-- The Hoffman–Singleton graph, on the vertices `0, …, 49`. (`adj` is already symmetric and irreflexive, so
`fromRel` changes nothing: it is used because it needs no proofs in the definition.) -/
def hoffmanSingleton : SimpleGraph (Fin 50) :=
  SimpleGraph.fromRel fun u v => adj u v = true

instance : DecidableRel hoffmanSingleton.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (adj u v = true ∨ adj v u = true)))

/-- **The general form, for finite or infinite graphs.** Let `G` be a nonempty graph without triangles in
which any two different non-adjacent vertices have exactly one common neighbour, and every vertex has at
least 10 neighbours (possibly infinitely many). Then `G` has no realization in `PG(2, K)`.

Infinite graphs like this exist (see `README.md`; not proved here), so this statement has content even if
there is no Moore graph of degree 57. -/
theorem diameterTwo_not_realizable {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (tri : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (one : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃! z, G.Adj x z ∧ G.Adj y z)
    (deg : ∀ v (F : Finset V), F.card < 10 → ∃ w, G.Adj v w ∧ w ∉ F)
    (K : Type*) [DivisionRing K] :
    ¬ ∃ (p : V → ℙ K (Fin 3 → K)) (l : V → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, G.Adj u v → (p u).submodule ≤ l v := by
  sorry

/-- **Moore graphs of degree at least 10.** Let `G` be a strongly regular graph with parameters
`(n, k, 0, 1)`, that is, a
Moore graph of diameter 2 and degree `k`, with `k ≥ 10`. Let `K` be a division ring. There are no
different points `p v` and different lines `l v` of `PG(2, K)`, one of each for every vertex, such that
`p u` lies on `l v` whenever `u` and `v` are adjacent. A line is a 2-dimensional subspace of `K³`.

By a theorem of Hoffman and Singleton (1960), not used or proved here, such a graph has `k = 57` and
`n = 3250`. Whether one exists is an open problem. If none exists, this theorem holds for lack of examples,
and `diameterTwo_not_realizable` is the one with content. -/
theorem moore_not_realizable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} (hG : G.IsSRGWith n k 0 1) (hk : 10 ≤ k)
    (K : Type*) [DivisionRing K] :
    ¬ ∃ (p : V → ℙ K (Fin 3 → K)) (l : V → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, G.Adj u v → (p u).submodule ≤ l v := by
  sorry

/-- `hoffmanSingleton` is strongly regular with parameters `(50, 7, 0, 1)`. By a theorem of Hoffman and
Singleton (1960), not used or proved here, it is the only such graph. -/
theorem hoffmanSingleton_isSRGWith : hoffmanSingleton.IsSRGWith 50 7 0 1 := by
  sorry

/-- **The case of degree 7.** The same statement for the Hoffman–Singleton graph. -/
theorem hoffmanSingleton_not_realizable (K : Type*) [DivisionRing K] :
    ¬ ∃ (p : Fin 50 → ℙ K (Fin 3 → K)) (l : Fin 50 → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, hoffmanSingleton.Adj u v → (p u).submodule ≤ l v := by
  sorry

/-- **Corollary.** A Moore graph of diameter 2 and degree at least 10 is not a subgraph, induced or not, of
a polarity graph of `PG(2, K)`. Here `π` is any injective map from points to lines, and `H` is any graph on
the points in which adjacent points `x`, `y` satisfy `x ∈ π y`. A polarity also satisfies
`x ∈ π y ↔ y ∈ π x`. The theorem doesn't need that, so it isn't assumed. -/
theorem moore_not_in_polarity_graph {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} (hG : G.IsSRGWith n k 0 1) (hk : 10 ≤ k)
    (K : Type*) [DivisionRing K]
    (π : ℙ K (Fin 3 → K) → Submodule K (Fin 3 → K)) (hinj : Function.Injective π)
    (hdim : ∀ x, finrank K (π x) = 2)
    (H : SimpleGraph (ℙ K (Fin 3 → K))) (hH : ∀ x y, H.Adj x y → x.submodule ≤ π y) :
    ¬ G.IsContained H := by
  sorry

/-- **Corollary.** The Hoffman–Singleton graph is not a subgraph, induced or not, of a polarity graph of
`PG(2, K)`. The hypotheses are those of `moore_not_in_polarity_graph`. -/
theorem hoffmanSingleton_not_in_polarity_graph
    (K : Type*) [DivisionRing K]
    (π : ℙ K (Fin 3 → K) → Submodule K (Fin 3 → K)) (hinj : Function.Injective π)
    (hdim : ∀ x, finrank K (π x) = 2)
    (H : SimpleGraph (ℙ K (Fin 3 → K))) (hH : ∀ x y, H.Adj x y → x.submodule ≤ π y) :
    ¬ hoffmanSingleton.IsContained H := by
  sorry

end MoorePlane
