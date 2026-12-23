module

public import MoorePlane.General
public import MoorePlane.HoffmanSingleton
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The theorems of `Challenge.lean`, proved
-/

public section

namespace MoorePlane

open Module
open scoped LinearAlgebra.Projectivization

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
  classical
  rintro ⟨p, l, hp, hl, h2, h⟩
  refine general (G := G) ⟨?_, ?_, ?_, ?_⟩ p l hp hl h2 fun u v a => ?_
  · intro x y z a b c; exact tri x y z a b c
  · intro x y a b hxy h1 h3 h4 h5
    exact (one x y hxy fun e => tri a x y h1 e h3).unique ⟨h1.symm, h3.symm⟩ ⟨h4.symm, h5.symm⟩
  · intro x y hxy e
    obtain ⟨z, ⟨h1, h3⟩, -⟩ := one x y hxy e
    exact ⟨z, h1.symm, h3.symm⟩
  · intro v F hF; obtain ⟨w, hw, hn⟩ := deg v F hF; exact ⟨w, hw.symm, hn⟩
  · have := h u v a
    rwa [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this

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
  rintro ⟨p, l, hp, hl, h2, h⟩
  refine general (G := G) ⟨?_, ?_, ?_, ?_⟩ p l hp hl h2 fun u v a => ?_
  · intro x y z h1 h3 h4
    have := hG.of_adj x z h4
    rw [Fintype.card_eq_zero_iff] at this
    exact this.false ⟨y, h1, h3.symm⟩
  · intro x y a b hxy h1 h3 h4 h5
    by_cases e : G.Adj x y
    · have := hG.of_adj x y e
      rw [Fintype.card_eq_zero_iff] at this
      exact (this.false ⟨a, h1.symm, h3.symm⟩).elim
    · have := hG.of_not_adj hxy e
      rw [Fintype.card_eq_one_iff] at this
      obtain ⟨z, hz⟩ := this
      exact congrArg Subtype.val ((hz ⟨a, h1.symm, h3.symm⟩).trans (hz ⟨b, h4.symm, h5.symm⟩).symm)
  · intro x y hxy e
    have := hG.of_not_adj hxy e
    rw [Fintype.card_eq_one_iff] at this
    obtain ⟨⟨z, h1, h3⟩, -⟩ := this
    exact ⟨z, h1.symm, h3.symm⟩
  · intro v F hF
    have : F.card < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree, hG.regular v]; omega
    obtain ⟨w, hw, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card this
    exact ⟨w, ((G.mem_neighborFinset v w).mp hw).symm, hn⟩
  · have := h u v a
    rwa [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this

/-- `hoffmanSingleton` is strongly regular with parameters `(50, 7, 0, 1)`. By a theorem of Hoffman and
Singleton (1960), not used or proved here, it is the only such graph. -/
theorem hoffmanSingleton_isSRGWith : hoffmanSingleton.IsSRGWith 50 7 0 1 := by
  refine ⟨by simp, fun v => ?_, fun u v => ?_, fun u v => ?_⟩
  · revert v; decide +kernel
  · revert u v; decide +kernel
  · revert u v; decide +kernel

/-- **The case of degree 7.** The same statement for the Hoffman–Singleton graph. -/
theorem hoffmanSingleton_not_realizable (K : Type*) [DivisionRing K] :
    ¬ ∃ (p : Fin 50 → ℙ K (Fin 3 → K)) (l : Fin 50 → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, hoffmanSingleton.Adj u v → (p u).submodule ≤ l v := by
  rintro ⟨p, l, hp, hl, h2, h⟩
  refine hoffmanSingleton_aux p l hp hl h2 fun u v a => ?_
  have := h u v ((hoffmanSingleton_adj u v).mpr a)
  rwa [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this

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
  rintro ⟨f⟩
  exact moore_not_realizable G hG hk K ⟨f, fun v => π (f v), f.injective, fun u v h => f.injective (hinj h),
    fun v => hdim _, fun u v h => hH _ _ (f.toHom.map_adj h)⟩

/-- **Corollary.** The Hoffman–Singleton graph is not a subgraph, induced or not, of a polarity graph of
`PG(2, K)`. The hypotheses are those of `moore_not_in_polarity_graph`. -/
theorem hoffmanSingleton_not_in_polarity_graph
    (K : Type*) [DivisionRing K]
    (π : ℙ K (Fin 3 → K) → Submodule K (Fin 3 → K)) (hinj : Function.Injective π)
    (hdim : ∀ x, finrank K (π x) = 2)
    (H : SimpleGraph (ℙ K (Fin 3 → K))) (hH : ∀ x y, H.Adj x y → x.submodule ≤ π y) :
    ¬ hoffmanSingleton.IsContained H := by
  rintro ⟨f⟩
  exact hoffmanSingleton_not_realizable K ⟨f, fun v => π (f v), f.injective, fun u v h => f.injective (hinj h),
    fun v => hdim _, fun u v h => hH _ _ (f.toHom.map_adj h)⟩

end MoorePlane
