module

public import HoffmanSingletonPlane.Proof
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The theorems of `Challenge.lean`, proved
-/

public section

namespace HoffmanSingletonPlane

open Module
open scoped LinearAlgebra.Projectivization

/-- `graph` is strongly regular with parameters `(50, 7, 0, 1)`. By a theorem of Hoffman and
Singleton (1960), not used or proved here, it is the only such graph. -/
theorem graph_isSRGWith : graph.IsSRGWith 50 7 0 1 := by
  refine ⟨by simp, fun v => ?_, fun u v => ?_, fun u v => ?_⟩
  · revert v; decide +kernel
  · revert u v; decide +kernel
  · revert u v; decide +kernel

/-- Every plane of `K³` has a normal vector. -/
theorem normal {K : Type*} [Field K] (W : Submodule K (Fin 3 → K)) (h : finrank K W = 2) :
    ∃ n : Fin 3 → K, n ≠ 0 ∧ ∀ v, v ∈ W ↔ v ⬝ᵥ n = 0 := by
  have hlt : W < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    rw [e, finrank_top, finrank_fin_fun] at h; omega
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top W hlt
  have hs : Function.Surjective f := LinearMap.surjective hf
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, finrank_fin_fun] at hr
  have he : W = LinearMap.ker f := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun h0 => hf ?_, fun v => ?_⟩
  · ext1 i; ext
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.zero_apply]
    rw [← this]; congr 1; funext j; simp [Pi.single_apply, eq_comm]
  · rw [he, LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f v]; rfl

/-- **Main theorem.** Let `K` be a field. There are no 50 different points `p v` and 50 different
lines `l v` of `PG(2, K)` such that `p u` lies on `l v` whenever `u` and `v` are adjacent in the
Hoffman–Singleton graph. A line of `PG(2, K)` is a 2-dimensional subspace of `K³`. -/
theorem not_realizable (K : Type*) [Field K] :
    ¬ ∃ (p : Fin 50 → ℙ K (Fin 3 → K)) (l : Fin 50 → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, graph.Adj u v → (p u).submodule ≤ l v := by
  rintro ⟨p, l, hp, hl, h2, h⟩
  choose n hn hW using fun v => normal (l v) (h2 v)
  have key : ∀ u v, graph.Adj u v →
      Projectivization.orthogonal (p u) (Projectivization.mk K (n v) (hn v)) := by
    intro u v a
    have hle := h u v a
    generalize p u = x at hle ⊢
    induction x with | h w hw =>
    rw [Projectivization.orthogonal_mk hw (hn v), ← hW]
    rwa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hle
  have hinj : ∀ u v, u ≠ v →
      Projectivization.mk K (n u) (hn u) ≠ Projectivization.mk K (n v) (hn v) := by
    intro u v e q
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (hn u) (hn v)).mp q
    have hc0 : c ≠ 0 := by rintro rfl; exact hn u (by rw [← hc, zero_smul])
    refine e (hl ?_)
    ext x
    rw [hW, hW, ← hc, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc0]
  exact Copy.false (P := fun u => ofFun (p u).rep)
    (L := fun v => ofFun (Projectivization.mk K (n v) (hn v)).rep)
    ⟨fun u v e => ind_of_ne fun q => e (hp q), fun u v e => ind_of_ne (hinj u v e),
     fun u v a => dot_of_orthogonal (key u v a)⟩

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
  rintro ⟨f⟩
  exact not_realizable K ⟨f, fun v => π (f v), f.injective, fun u v h => f.injective (hinj h),
    fun v => hdim _, fun u v h => hG _ _ (f.toHom.map_adj h)⟩

end HoffmanSingletonPlane
