import Challenge
open Module
open scoped LinearAlgebra.Projectivization
namespace Rev
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

theorem li {x y : ℙ K V} (h : x ≠ y) : LinearIndependent K ![x.rep, y.rep] := by
  rw [LinearIndependent.pair_iff' x.rep_ne_zero]
  intro a ha
  apply h
  rw [← x.mk_rep, ← y.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' K _ _ y.rep_ne_zero x.rep_ne_zero).mpr ⟨a, ha⟩).symm

theorem span_eq {l : Submodule K V} (hl : finrank K l = 2) {x y : V} (h : LinearIndependent K ![x, y])
    (hx : x ∈ l) (hy : y ∈ l) : Submodule.span K {x, y} = l := by
  have : FiniteDimensional K l := FiniteDimensional.of_finrank_pos (by omega)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro z (rfl | rfl) <;> assumption
  · have := finrank_span_eq_card h
    have e : Set.range ![x, y] = {x, y} := by ext z; simp [eq_comm, or_comm]
    rw [e, Fintype.card_fin] at this
    rw [this, hl]

/-- two nonzero vectors on two different lines are proportional -/
theorem meet {l m : Submodule K V} (hl : finrank K l = 2) (hm : finrank K m = 2) (hne : l ≠ m) {x y : V}
    (hx : x ≠ 0) (h1 : x ∈ l) (h2 : x ∈ m) (h3 : y ∈ l) (h4 : y ∈ m) : ∃ a : K, a • x = y := by
  by_contra h
  have h' : LinearIndependent K ![x, y] := (LinearIndependent.pair_iff' hx).mpr (fun a ha => h ⟨a, ha⟩)
  exact hne ((span_eq hl h' h1 h3).symm.trans (span_eq hm h' h2 h4))

/-- Desargues, with the nondegeneracy coming only from "different points, different lines". -/
theorem desargues (o a0 a1 a2 b0 b1 b2 c01 c02 c12 : ℙ K V)
    (s0 s1 s2 a01 a02 a12 b01 b02 b12 ax : Submodule K V)
    (f : ∀ l ∈ [s0, s1, s2, a01, a02, a12, b01, b02, b12, ax], finrank K l = 2)
    (hs : o ≠ a0 ∧ o ≠ a1 ∧ o ≠ a2 ∧ o ≠ b0 ∧ o ≠ b1 ∧ o ≠ b2 ∧ a0 ≠ b0 ∧ a1 ≠ b1 ∧ a2 ≠ b2 ∧ a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2)
    (hl : a01 ≠ b01 ∧ a02 ≠ b02 ∧ a12 ≠ b12)
    (i0 : o.rep ∈ s0 ∧ a0.rep ∈ s0 ∧ b0.rep ∈ s0) (i1 : o.rep ∈ s1 ∧ a1.rep ∈ s1 ∧ b1.rep ∈ s1)
    (i2 : o.rep ∈ s2 ∧ a2.rep ∈ s2 ∧ b2.rep ∈ s2)
    (j01 : a0.rep ∈ a01 ∧ a1.rep ∈ a01 ∧ c01.rep ∈ a01) (k01 : b0.rep ∈ b01 ∧ b1.rep ∈ b01 ∧ c01.rep ∈ b01)
    (j02 : a0.rep ∈ a02 ∧ a2.rep ∈ a02 ∧ c02.rep ∈ a02) (k02 : b0.rep ∈ b02 ∧ b2.rep ∈ b02 ∧ c02.rep ∈ b02)
    (j12 : a1.rep ∈ a12 ∧ a2.rep ∈ a12 ∧ c12.rep ∈ a12) (k12 : b1.rep ∈ b12 ∧ b2.rep ∈ b12 ∧ c12.rep ∈ b12)
    (x02 : c02.rep ∈ ax) (x12 : c12.rep ∈ ax) : c01.rep ∈ ax := by
  have dec : ∀ {a b : ℙ K V} {s : Submodule K V}, finrank K s = 2 → a ≠ b → o ≠ b → o.rep ∈ s → a.rep ∈ s → b.rep ∈ s →
      ∃ x y : K, x ≠ 0 ∧ x • a.rep + y • b.rep = o.rep := by
    intro a b s h2 hab hob ho ha hb
    rw [← span_eq h2 (li hab) ha hb, Submodule.mem_span_pair] at ho
    obtain ⟨x, y, h⟩ := ho
    refine ⟨x, y, ?_, h⟩
    rintro rfl
    rw [zero_smul, zero_add] at h
    exact ((LinearIndependent.pair_iff' b.rep_ne_zero).mp (li hob.symm)) y h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨f0, f1, f2, g01, g02, g12, h01, h02, h12, fx⟩ := f
  obtain ⟨n0, n1, n2, m0, m1, m2, q0, q1, q2, r01, r02, r12⟩ := hs
  obtain ⟨x0, y0, z0, e0⟩ := dec f0 q0 m0 i0.1 i0.2.1 i0.2.2
  obtain ⟨x1, y1, z1, e1⟩ := dec f1 q1 m1 i1.1 i1.2.1 i1.2.2
  obtain ⟨x2, y2, z2, e2⟩ := dec f2 q2 m2 i2.1 i2.2.1 i2.2.2
  -- the vector x_i a_i - x_j a_j = y_j b_j - y_i b_i spans c_ij
  have go : ∀ {ai aj bi bj c : ℙ K V} {l m : Submodule K V} {xi xj yi yj : K}, finrank K l = 2 → finrank K m = 2 → l ≠ m →
      ai ≠ aj → xi ≠ 0 → xi • ai.rep + yi • bi.rep = o.rep → xj • aj.rep + yj • bj.rep = o.rep →
      ai.rep ∈ l ∧ aj.rep ∈ l ∧ c.rep ∈ l → bi.rep ∈ m ∧ bj.rep ∈ m ∧ c.rep ∈ m →
      (∃ t : K, t • c.rep = xi • ai.rep - xj • aj.rep) ∧ (∃ t : K, t • (xi • ai.rep - xj • aj.rep) = c.rep) := by
    intro ai aj bi bj c l m xi xj yi yj hl hm hne hij hx ei ej ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
    have e : xi • ai.rep - xj • aj.rep = yj • bj.rep - yi • bi.rep := by
      rw [sub_eq_sub_iff_add_eq_add, ei, add_comm, ej]
    have w1 : xi • ai.rep - xj • aj.rep ∈ l := l.sub_mem (l.smul_mem _ p1) (l.smul_mem _ p2)
    have w2 : xi • ai.rep - xj • aj.rep ∈ m := by
      rw [e]; exact m.sub_mem (m.smul_mem _ q2) (m.smul_mem _ q1)
    have w0 : xi • ai.rep - xj • aj.rep ≠ 0 := by
      intro h0
      have := (LinearIndependent.pair_iff.mp (li hij)) xi (-xj) (by rw [neg_smul, ← sub_eq_add_neg, h0])
      exact hx this.1
    exact ⟨meet hl hm hne c.rep_ne_zero p3 q3 w1 w2, meet hl hm hne w0 w1 w2 p3 q3⟩
  obtain ⟨-, t01, u01⟩ := go g01 h01 hl.1 r01 z0 e0 e1 j01 k01
  obtain ⟨⟨t02, u02⟩, -⟩ := go g02 h02 hl.2.1 r02 z0 e0 e2 j02 k02
  obtain ⟨⟨t12, u12⟩, -⟩ := go g12 h12 hl.2.2 r12 z1 e1 e2 j12 k12
  have : x0 • a0.rep - x1 • a1.rep = t02 • c02.rep - t12 • c12.rep := by rw [u02, u12]; abel
  rw [← u01, this]
  exact ax.smul_mem _ (ax.sub_mem (ax.smul_mem _ x02) (ax.smul_mem _ x12))

/-- No realization in ANY projective space over ANY division ring, from Desargues alone. -/
theorem short (p : Fin 50 → ℙ K V) (l : Fin 50 → Submodule K V) (hp : Function.Injective p)
    (hl : Function.Injective l) (h2 : ∀ v, finrank K (l v) = 2)
    (h : ∀ u v, HoffmanSingletonPlane.adj u v = true → (p u).rep ∈ l v) : False := by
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
  obtain ⟨a, b, ha, hb, hc, hd, he⟩ : ∃ a b : Fin 50, HoffmanSingletonPlane.adj 0 a = true ∧ HoffmanSingletonPlane.adj b a = true ∧
      HoffmanSingletonPlane.adj b 15 = true ∧ (0 : Fin 50) ≠ b ∧ a ≠ 15 := by decide +kernel
  obtain ⟨c, hc'⟩ := meet (h2 a) (h2 15) (L _ _ he) (p 0).rep_ne_zero (h _ _ ha) key (h _ _ hb) (h _ _ hc)
  exact ((LinearIndependent.pair_iff' (p 0).rep_ne_zero).mp (li (P 0 b hd))) c hc'

/-- the repository's main theorem, for division rings -/
theorem not_realizable' (K : Type*) [DivisionRing K] :
    ¬ ∃ (p : Fin 50 → ℙ K (Fin 3 → K)) (l : Fin 50 → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, HoffmanSingletonPlane.graph.Adj u v → (p u).submodule ≤ l v := by
  rintro ⟨p, l, hp, hl, h2, h⟩
  refine short p l hp hl h2 fun u v a => ?_
  have := h u v a
  rwa [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
end Rev
#print axioms Rev.not_realizable'

/-- the repository's corollary shape is then immediate too; and the exact Challenge statement for fields: -/
example (K : Type*) [Field K] :
    ¬ ∃ (p : Fin 50 → ℙ K (Fin 3 → K)) (l : Fin 50 → Submodule K (Fin 3 → K)),
      Function.Injective p ∧ Function.Injective l ∧ (∀ v, finrank K (l v) = 2) ∧
      ∀ u v, HoffmanSingletonPlane.graph.Adj u v → (p u).submodule ≤ l v := Rev.not_realizable' K
