import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
open Module
open scoped LinearAlgebra.Projectivization
namespace Gen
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


/-- Diameter 2 and no triangles or squares, and at least 10 neighbours each. -/
structure Moore {W : Type*} (G : SimpleGraph W) : Prop where
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj x z → False
  uniq : ∀ {x y a b}, x ≠ y → G.Adj a x → G.Adj a y → G.Adj b x → G.Adj b y → a = b
  ex : ∀ {x y}, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y
  deg : ∀ v (F : Finset W), F.card < 10 → ∃ w, G.Adj w v ∧ w ∉ F

variable {W : Type*} {G : SimpleGraph W}

set_option maxHeartbeats 2000000 in
theorem general [DecidableEq W] [Nonempty W] (M : Moore G) (p : W → ℙ K V) (l : W → Submodule K V)
    (hp : Function.Injective p) (hl : Function.Injective l) (h2 : ∀ v, finrank K (l v) = 2)
    (h : ∀ u v, G.Adj u v → (p u).rep ∈ l v) : False := by
  classical
  have P : ∀ {u v}, u ≠ v → p u ≠ p v := fun e q => e (hp q)
  have Lx : ∀ {u v}, u ≠ v → l u ≠ l v := fun e q => e (hl q)
  -- two different points are never both on two different lines
  have sq : ∀ {x y a b}, x ≠ y → a ≠ b → (p x).rep ∈ l a → (p y).rep ∈ l a → (p x).rep ∈ l b →
      (p y).rep ∈ l b → False := by
    intro x y a b hxy hab h1 h3 h4 h5
    obtain ⟨c, hc⟩ := meet (h2 a) (h2 b) (Lx hab) (p x).rep_ne_zero h1 h4 h3 h5
    exact ((LinearIndependent.pair_iff' (p x).rep_ne_zero).mp (li (P hxy))) c hc
  have deg1 : ∀ v a, ∃ w, G.Adj w v ∧ w ≠ a := fun v a => by
    obtain ⟨w, hw, hn⟩ := M.deg v {a} (by simp)
    exact ⟨w, hw, by simpa using hn⟩
  -- a point is not on the line of a stranger
  have str : ∀ {u v}, u ≠ v → ¬ G.Adj u v → (p u).rep ∉ l v := by
    intro u v huv hn hin
    obtain ⟨k, hk1, hk2⟩ := M.ex huv hn
    obtain ⟨a, ha, hak⟩ := deg1 u k
    have hav : a ≠ v := by rintro rfl; exact hn ha.symm
    have hna : ¬ G.Adj a v := fun e => hak (M.uniq huv ha e hk1 hk2)
    obtain ⟨b, hb1, hb2⟩ := M.ex hav hna
    have hbu : u ≠ b := by rintro rfl; exact hn hb2
    exact sq hbu hav (h _ _ ha.symm) (h _ _ hb1) hin (h _ _ hb2)
  -- two friends are not both on their own lines
  have ab : ∀ {u v}, G.Adj u v → (p u).rep ∈ l u → (p v).rep ∈ l v → False := fun {u v} e hu hv =>
    sq e.ne e.ne hu (h _ _ e.symm) (h _ _ e) hv
  -- an edge with neither end on its own line
  obtain ⟨z2, z3, hz, a2, a3⟩ : ∃ z2 z3, G.Adj z2 z3 ∧ (p z2).rep ∉ l z2 ∧ (p z3).rep ∉ l z3 := by
    by_contra hc
    push Not at hc
    obtain ⟨x0⟩ := ‹Nonempty W›
    obtain ⟨y0, hy0, -⟩ := deg1 x0 x0
    obtain ⟨x, hx⟩ : ∃ x, (p x).rep ∉ l x := by
      by_cases e : (p x0).rep ∈ l x0
      · exact ⟨y0, fun e' => ab hy0 e' e⟩
      · exact ⟨x0, e⟩
    obtain ⟨y1, h1, -⟩ := deg1 x x
    obtain ⟨y2, h3, h12⟩ := deg1 x y1
    have b1 := hc x y1 h1.symm hx
    have b2 := hc x y2 h3.symm hx
    obtain ⟨r, hr, hrx⟩ := deg1 y1 x
    have hr2 : ¬ G.Adj r y2 := fun e => hrx (M.uniq h12.symm hr e h1.symm h3.symm)
    have hry : r ≠ y2 := by rintro rfl; exact ab hr b2 b1
    obtain ⟨s, hs1, hs2⟩ := M.ex hry hr2
    exact ab hs2 (hc r s hs1.symm fun e => ab hr e b1) b2
  -- a stranger-chooser
  have mex : ∀ x y, ∃ z, x ≠ y → ¬ G.Adj x y → G.Adj z x ∧ G.Adj z y := by
    intro x y
    by_cases e : x ≠ y ∧ ¬ G.Adj x y
    · obtain ⟨z, hz⟩ := M.ex e.1 e.2; exact ⟨z, fun _ _ => hz⟩
    · exact ⟨x, fun e1 e2 => absurd ⟨e1, e2⟩ e⟩
  choose m hm using mex
  have mu : ∀ {x y z}, x ≠ y → G.Adj z x → G.Adj z y → z = m x y := by
    intro x y z e h1 h3
    have := hm x y e fun q => M.tri h1 q h3
    exact M.uniq e h1 h3 this.1 this.2
  -- d, a stranger of z2 and z3
  obtain ⟨e, he, he3⟩ := deg1 z2 z3
  obtain ⟨d, hd, hdF⟩ := M.deg e {z2, m e z3} (lt_of_le_of_lt (Finset.card_le_two) (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdF
  have hd2 : ¬ G.Adj d z2 := fun q => M.tri hd he q
  have hd3 : ¬ G.Adj d z3 := fun q => hdF.2 (mu he3 hd q)
  have hdz2 : d ≠ z2 := hdF.1
  have hdz3 : d ≠ z3 := by rintro rfl; exact M.tri hd he hz.symm
  -- c and w 0, w 1, w 2 : four friends of d, strangers of z2 and z3
  have pick : ∀ F : Finset W, F.card < 8 → ∃ w, G.Adj w d ∧ w ∉ F ∧ ¬ G.Adj w z2 ∧ ¬ G.Adj w z3 := by
    intro F hF
    obtain ⟨w, hw, hn⟩ := M.deg d (insert (m d z2) (insert (m d z3) F))
      (lt_of_le_of_lt ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))) (by omega))
    simp only [Finset.mem_insert, not_or] at hn
    exact ⟨w, hw, hn.2.2, fun q => hn.1 (mu hdz2 hw q), fun q => hn.2.1 (mu hdz3 hw q)⟩
  obtain ⟨c, cd, -, c2, c3⟩ := pick ∅ (by simp)
  obtain ⟨w0, wd0, wn0, w02, w03⟩ := pick {c} (by simp)
  obtain ⟨w1, wd1, wn1, w12, w13⟩ := pick {c, w0} (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  obtain ⟨w2, wd2, wn2, w22, w23⟩ := pick {c, w0, w1} (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at wn0 wn1 wn2
  have nz2 : ∀ {w}, G.Adj w d → w ≠ z2 := by rintro w hw rfl; exact hd2 hw.symm
  have nz3 : ∀ {w}, G.Adj w d → w ≠ z3 := by rintro w hw rfl; exact hd3 hw.symm
  -- facts about x = m w z for a friend w of d, w ≠ c, z ∈ {z2, z3}
  have X : ∀ {w z}, G.Adj w d → w ≠ c → ¬ G.Adj w z → w ≠ z → ¬ G.Adj d z →
      G.Adj (m w z) w ∧ G.Adj (m w z) z ∧ ¬ G.Adj c (m w z) ∧ c ≠ m w z := by
    intro w z hw hwc hn hne hdz
    obtain ⟨x1, x2⟩ := hm w z hne hn
    refine ⟨x1, x2, fun q => ?_, fun q => ?_⟩
    · have : m w z = d := M.uniq hwc x1 q.symm hw.symm cd.symm
      exact hdz (this ▸ x2)
    · exact M.tri (q ▸ x1) hw cd
  -- the choice of a, then of b
  have pickAB : ∀ (z : W) (F : Finset W), F.card ≤ 4 → c ≠ z →
      (∀ w, w = w0 ∨ w = w1 ∨ w = w2 → ¬ G.Adj w z ∧ w ≠ z) → ¬ G.Adj d z → ∃ a, G.Adj a c ∧ a ≠ d ∧ a ∉ F ∧ ¬ G.Adj a z ∧
      ∀ w, w = w0 ∨ w = w1 ∨ w = w2 → ¬ G.Adj a (m w z) := by
    intro z F hF hcz hw hdz
    obtain ⟨a, ha, hn⟩ := M.deg c (insert d (insert (m c z) (insert (m c (m w0 z)) (insert (m c (m w1 z)) (F ∪ {m c (m w2 z)})))))
      (by
        have h1 := Finset.card_union_le F {m c (m w2 z)}
        have h3 := Finset.card_insert_le (m c (m w1 z)) (F ∪ {m c (m w2 z)})
        have h4 := Finset.card_insert_le (m c (m w0 z)) (insert (m c (m w1 z)) (F ∪ {m c (m w2 z)}))
        have h5 := Finset.card_insert_le (m c z) (insert (m c (m w0 z)) (insert (m c (m w1 z)) (F ∪ {m c (m w2 z)})))
        have h6 := Finset.card_insert_le d (insert (m c z) (insert (m c (m w0 z)) (insert (m c (m w1 z)) (F ∪ {m c (m w2 z)}))))
        rw [Finset.card_singleton] at h1
        omega)
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hn
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
    refine ⟨a, ha, n1, n5, fun q => n2 (mu hcz ha q), ?_⟩
    rintro w (rfl | rfl | rfl) q
    · exact n3 (mu (X wd0 wn0 (hw _ (by simp)).1 (hw _ (by simp)).2 hdz).2.2.2 ha q)
    · exact n4 (mu (X wd1 wn1.1 (hw _ (by simp)).1 (hw _ (by simp)).2 hdz).2.2.2 ha q)
    · exact n6 (mu (X wd2 wn2.1 (hw _ (by simp)).1 (hw _ (by simp)).2 hdz).2.2.2 ha q)
  have W2 : ∀ w, w = w0 ∨ w = w1 ∨ w = w2 → ¬ G.Adj w z2 ∧ w ≠ z2 := by
    rintro w (rfl | rfl | rfl) <;> exact ⟨by assumption, nz2 (by assumption)⟩
  have W3 : ∀ w, w = w0 ∨ w = w1 ∨ w = w2 → ¬ G.Adj w z3 ∧ w ≠ z3 := by
    rintro w (rfl | rfl | rfl) <;> exact ⟨by assumption, nz3 (by assumption)⟩
  have Wd : ∀ w, w = w0 ∨ w = w1 ∨ w = w2 → G.Adj w d ∧ w ≠ c := by
    rintro w (rfl | rfl | rfl)
    exacts [⟨wd0, wn0⟩, ⟨wd1, wn1.1⟩, ⟨wd2, wn2.1⟩]
  obtain ⟨a, ac, ad, -, az, ax⟩ := pickAB z2 ∅ (by simp) (nz2 cd) W2 hd2
  let u : W → W := fun w => m a (m w z2)
  obtain ⟨b, bc, bd, bF, bz, bx⟩ := pickAB z3
    {a, m c (m (u w0) (m w0 z3)), m c (m (u w1) (m w1 z3)), m c (m (u w2) (m w2 z3))}
    Finset.card_le_four (nz3 cd) W3 hd3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at bF
  obtain ⟨ba, bF0, bF1, bF2⟩ := bF
  let v : W → W := fun w => m b (m w z3)
  -- everything about one triangle u w, v w, w
  have T : ∀ w, w = w0 ∨ w = w1 ∨ w = w2 → G.Adj (u w) a ∧ G.Adj (u w) (m w z2) ∧ G.Adj (v w) b ∧
      G.Adj (v w) (m w z3) ∧ c ≠ u w ∧ c ≠ v w ∧ u w ≠ v w ∧ u w ≠ w ∧ v w ≠ w ∧ ¬ G.Adj (u w) (v w) := by
    intro w hw
    obtain ⟨x1, x2, x3, x4⟩ := X (Wd w hw).1 (Wd w hw).2 (W2 w hw).1 (W2 w hw).2 hd2
    obtain ⟨y1, y2, y3, y4⟩ := X (Wd w hw).1 (Wd w hw).2 (W3 w hw).1 (W3 w hw).2 hd3
    have hax : a ≠ m w z2 := by intro q; exact x3 (q ▸ ac.symm)
    have hbx : b ≠ m w z3 := by intro q; exact y3 (q ▸ bc.symm)
    obtain ⟨u1, u2⟩ := hm a (m w z2) hax (ax w hw)
    obtain ⟨v1, v2⟩ := hm b (m w z3) hbx (bx w hw)
    have cu : c ≠ u w := by intro q; exact x3 (by rw [q]; exact u2)
    have cv : c ≠ v w := by intro q; exact y3 (by rw [q]; exact v2)
    refine ⟨u1, u2, v1, v2, cu, cv, ?_, ?_, ?_, ?_⟩
    · intro q; exact cu (M.uniq (Ne.symm ba) ac.symm bc.symm u1 (by rw [q]; exact v1))
    · intro q; exact (Wd w hw).2 (M.uniq ad (q ▸ u1) (Wd w hw).1 ac.symm cd)
    · intro q; exact (Wd w hw).2 (M.uniq bd (q ▸ v1) (Wd w hw).1 bc.symm cd)
    · intro q
      have e1 : u w ≠ m w z3 := by intro q'; exact M.tri u2 x1 (q'.symm ▸ y1 : G.Adj (u w) w)
      have e2 : v w = m (u w) (m w z3) := mu e1 q.symm v2
      have e3 : b = m c (v w) := mu cv bc v1.symm
      rw [e2] at e3
      rcases hw with rfl | rfl | rfl
      exacts [bF0 e3, bF1 e3, bF2 e3]
  -- the axis
  have hz23 : z2 ≠ z3 := hz.ne
  let A : Submodule K V := Submodule.span K {(p z2).rep, (p z3).rep}
  have hA : finrank K A = 2 := by
    have := finrank_span_eq_card (li (P hz23))
    have e : Set.range ![(p z2).rep, (p z3).rep] = {(p z2).rep, (p z3).rep} := by ext z; simp [eq_comm, or_comm]
    rwa [e, Fintype.card_fin] at this
  have A2 : (p z2).rep ∈ A := Submodule.subset_span (by simp)
  have A3 : (p z3).rep ∈ A := Submodule.subset_span (by simp)
  -- no other point of the network is on the axis
  have half : ∀ {q z z'}, G.Adj z z' → (p z').rep ∉ l z' → (p z).rep ∈ A → (p z').rep ∈ A → (p q).rep ∈ A →
      q ≠ z → ¬ G.Adj q z → False := by
    intro q z z' hzz na h1 h3 hq hqz hn
    obtain ⟨t, t1, t2⟩ := M.ex hqz hn
    have e : l t = A := (span_eq (h2 t) (li (P hqz)) (h _ _ t1.symm) (h _ _ t2.symm)).symm.trans
      (span_eq hA (li (P hqz)) hq h1)
    have h3' : (p z').rep ∈ l t := e ▸ h3
    by_cases ht : z' = t
    · subst ht; exact na h3'
    · exact str ht (fun q' => M.tri t2 hzz q'.symm) h3'
  have axis : ∀ q, (p q).rep ∈ A → q ≠ z2 → q ≠ z3 → False := by
    intro q hq e2 e3
    by_cases n2 : G.Adj q z2
    · exact half hz.symm a2 A3 A2 hq e3 fun n3 => M.tri n2 hz n3
    · exact half hz a3 A2 A3 hq e2 n2
  -- the third sides
  have S : ∀ w, w = w0 ∨ w = w1 ∨ w = w2 → G.Adj (m (u w) (v w)) (u w) ∧ G.Adj (m (u w) (v w)) (v w) ∧
      ¬ G.Adj (m (u w) (v w)) z2 ∧ ¬ G.Adj (m (u w) (v w)) z3 := by
    intro w hw
    obtain ⟨u1, u2, v1, v2, cu, cv, uv, uw, vw, nn⟩ := T w hw
    obtain ⟨x1, x2, x3, x4⟩ := X (Wd w hw).1 (Wd w hw).2 (W2 w hw).1 (W2 w hw).2 hd2
    obtain ⟨y1, y2, y3, y4⟩ := X (Wd w hw).1 (Wd w hw).2 (W3 w hw).1 (W3 w hw).2 hd3
    obtain ⟨s1, s2⟩ := hm (u w) (v w) uv nn
    have uz : u w ≠ z2 := by intro q; exact az (by rw [← q]; exact u1.symm)
    have vz : v w ≠ z3 := by intro q; exact bz (by rw [← q]; exact v1.symm)
    have xy : m w z2 ≠ m w z3 := by intro q; exact M.tri (q ▸ x2) hz y2
    refine ⟨s1, s2, fun q => ?_, fun q => ?_⟩
    · have e1 : m (u w) (v w) = m w z2 := M.uniq uz s1 q u2.symm x2
      exact vw (M.uniq xy (by rw [← e1]; exact s2.symm) v2 x1.symm y1.symm)
    · have e1 : m (u w) (v w) = m w z3 := M.uniq vz s2 q v2.symm y2
      exact uw (M.uniq xy u2 (by rw [← e1]; exact s1.symm) x1.symm y1.symm)
  -- two triangles: Desargues puts the meeting point of the third sides on the axis
  have D : ∀ w w', (w = w0 ∨ w = w1 ∨ w = w2) → (w' = w0 ∨ w' = w1 ∨ w' = w2) → w ≠ w' →
      m (u w) (v w) ≠ m (u w') (v w') ∧ G.Adj (m (u w) (v w)) (m (u w') (v w')) := by
    intro w w' hw hw' hne
    obtain ⟨u1, u2, v1, v2, cu, cv, uv, uw, vw, nn⟩ := T w hw
    obtain ⟨u1', u2', v1', v2', cu', cv', uv', uw', vw', nn'⟩ := T w' hw'
    obtain ⟨x1, x2, x3, x4⟩ := X (Wd w hw).1 (Wd w hw).2 (W2 w hw).1 (W2 w hw).2 hd2
    obtain ⟨y1, y2, y3, y4⟩ := X (Wd w hw).1 (Wd w hw).2 (W3 w hw).1 (W3 w hw).2 hd3
    obtain ⟨x1', x2', x3', x4'⟩ := X (Wd w' hw').1 (Wd w' hw').2 (W2 w' hw').1 (W2 w' hw').2 hd2
    obtain ⟨y1', y2', y3', y4'⟩ := X (Wd w' hw').1 (Wd w' hw').2 (W3 w' hw').1 (W3 w' hw').2 hd3
    obtain ⟨s1, s2, s3, s4⟩ := S w hw
    obtain ⟨s1', s2', s3', s4'⟩ := S w' hw'
    have uz : u w ≠ z2 := by intro q; exact az (by rw [← q]; exact u1.symm)
    have vz : v w ≠ z3 := by intro q; exact bz (by rw [← q]; exact v1.symm)
    have xx : m w z2 ≠ m w' z2 := by
      intro q
      have : m w z2 = d := M.uniq hne x1 (q ▸ x1') (Wd w hw).1.symm (Wd w' hw').1.symm
      exact hd2 (this ▸ x2)
    have yy : m w z3 ≠ m w' z3 := by
      intro q
      have : m w z3 = d := M.uniq hne y1 (q ▸ y1') (Wd w hw).1.symm (Wd w' hw').1.symm
      exact hd3 (this ▸ y2)
    have uu : u w ≠ u w' := by
      intro q; exact uz (M.uniq xx u2 (by rw [q]; exact u2') x2.symm x2'.symm)
    have vv : v w ≠ v w' := by
      intro q; exact vz (M.uniq yy v2 (by rw [q]; exact v2') y2.symm y2'.symm)
    have ss : m (u w) (v w) ≠ m (u w') (v w') := by
      intro q
      have : m (u w) (v w) = a := M.uniq uu s1 (by rw [q]; exact s1') u1.symm u1'.symm
      exact cv (M.uniq (Ne.symm ba) ac.symm bc.symm (by rw [← this]; exact s2.symm) v1)
    refine ⟨ss, ?_⟩
    by_contra hn
    obtain ⟨q, q1, q2⟩ := M.ex ss hn
    refine axis q ?_ (by rintro rfl; exact s3 q1.symm) (by rintro rfl; exact s4 q1.symm)
    refine desargues (p c) (p (u w)) (p (v w)) (p w) (p (u w')) (p (v w')) (p w') (p q) (p z2) (p z3)
      (l a) (l b) (l d) (l (m (u w) (v w))) (l (m w z2)) (l (m w z3)) (l (m (u w') (v w'))) (l (m w' z2)) (l (m w' z3)) A
      ?_ ⟨P cu, P cv, P (Wd w hw).2.symm, P cu', P cv', P (Wd w' hw').2.symm, P uu, P vv, P hne, P uv, P uw, P vw⟩
      ⟨Lx ss, Lx xx, Lx yy⟩ ⟨h _ _ ac.symm, h _ _ u1, h _ _ u1'⟩ ⟨h _ _ bc.symm, h _ _ v1, h _ _ v1'⟩
      ⟨h _ _ cd, h _ _ (Wd w hw).1, h _ _ (Wd w' hw').1⟩ ⟨h _ _ s1.symm, h _ _ s2.symm, h _ _ q1⟩
      ⟨h _ _ s1'.symm, h _ _ s2'.symm, h _ _ q2⟩ ⟨h _ _ u2, h _ _ x1.symm, h _ _ x2.symm⟩
      ⟨h _ _ u2', h _ _ x1'.symm, h _ _ x2'.symm⟩ ⟨h _ _ v2, h _ _ y1.symm, h _ _ y2.symm⟩
      ⟨h _ _ v2', h _ _ y1'.symm, h _ _ y2'.symm⟩ A2 A3
    intro m' hm'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact h2 _ | exact hA
  -- three third sides, pairwise friends: a triangle
  exact M.tri (D w0 w1 (by simp) (by simp) (Ne.symm wn1.2)).2 (D w1 w2 (by simp) (by simp) (Ne.symm wn2.2.2)).2
    (D w0 w2 (by simp) (by simp) (Ne.symm wn2.2.1)).2

/-- Every strongly regular graph with parameters (n, k, 0, 1), k ≥ 10: in particular the missing Moore graph of degree 57. -/
theorem moore_not_realizable {n k : ℕ} [Fintype W] [DecidableEq W] [DecidableRel G.Adj] [Nonempty W]
    (hG : G.IsSRGWith n k 0 1) (hk : 10 ≤ k) (K : Type*) [DivisionRing K] :
    ¬ ∃ (p : W → ℙ K (Fin 3 → K)) (l : W → Submodule K (Fin 3 → K)),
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
end Gen
#print axioms Gen.general
#print axioms Gen.moore_not_realizable
