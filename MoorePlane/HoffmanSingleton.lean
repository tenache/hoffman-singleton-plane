module

public import MoorePlane.Desargues
public import MoorePlane.Graph

/-!
# The Hoffman–Singleton graph is not realizable

One Desargues configuration, with centre `p 25`, is enough.
-/

@[expose] public section

namespace MoorePlane

open Module
open scoped LinearAlgebra.Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Desargues puts `p 0` on `l 15`, although 0 and 15 are different and not adjacent. -/
theorem hoffmanSingleton_aux (p : Fin 50 → ℙ K V) (l : Fin 50 → Submodule K V) (hp : Function.Injective p)
    (hl : Function.Injective l) (h2 : ∀ v, finrank K (l v) = 2)
    (h : ∀ u v, adj u v = true → (p u).rep ∈ l v) : False := by
  have P : ∀ u v : Fin 50, u ≠ v → p u ≠ p v := fun u v e q => e (hp q)
  have L : ∀ u v : Fin 50, u ≠ v → l u ≠ l v := fun u v e q => e (hl q)
  have key : (p 0).rep ∈ l 15 := by
    refine desargues (p 25) (p 2) (p 26) (p 43) (p 29) (p 3) (p 37) (p 0) (p 33) (p 47)
      (l 27) (l 28) (l 5) (l 1) (l 3) (l 21) (l 4) (l 24) (l 2) (l 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h2 _
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact P _ _ (by decide)
    · refine ⟨?_, ?_, ?_⟩ <;> exact L _ _ (by decide)
    all_goals first | exact h _ _ (by decide) | (refine ⟨?_, ?_, ?_⟩ <;> exact h _ _ (by decide))
  -- 0 and 15 are different and not adjacent; path 0, 1, b, 15
  obtain ⟨a, b, ha, hb, hc, hd, he⟩ : ∃ a b : Fin 50, adj 0 a = true ∧ adj b a = true ∧
      adj b 15 = true ∧ (0 : Fin 50) ≠ b ∧ a ≠ 15 := by decide +kernel
  obtain ⟨c, hc'⟩ := meet (h2 a) (h2 15) (L _ _ he) (p 0).rep_ne_zero (h _ _ ha) key (h _ _ hb) (h _ _ hc)
  exact ((LinearIndependent.pair_iff' (p 0).rep_ne_zero).mp (li (P 0 b hd))) c hc'

end MoorePlane
