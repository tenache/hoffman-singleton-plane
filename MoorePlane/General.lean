module

public import MoorePlane.Desargues
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Graphs of diameter 2 without triangles or 4-cycles

1. `str`: if `u ≠ v` are not adjacent, `p u` is not on `l v`.
2. Choose adjacent `z2`, `z3`, neither on its own line. The *axis* is the line through `p z2` and `p z3`.
   `axis`: no other point `p q` is on it.
3. Choose a vertex `d`, neighbours `c`, `w0`, `w1`, `w2` of `d`, and neighbours `a`, `b` of `c`. For each `w`,
   the triangle `u w, v w, w` has its vertices on the lines `a`, `b`, `d` through `p c`, a side through `z2` and
   a side through `z3`. Its third side is the common neighbour of `u w` and `v w`.
4. `D`: if two of the three third sides are not adjacent, they have a common neighbour `q`, and by Desargues
   `p q` is on the axis, against step 2. So the three third sides are pairwise adjacent: a triangle.
-/

@[expose] public section

namespace MoorePlane

open Module
open scoped LinearAlgebra.Projectivization

/-- Diameter 2, no triangles, no 4-cycles, and at least 10 neighbours for every vertex. -/
structure Moore {W : Type*} (G : SimpleGraph W) : Prop where
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj x z → False
  uniq : ∀ {x y a b}, x ≠ y → G.Adj a x → G.Adj a y → G.Adj b x → G.Adj b y → a = b
  ex : ∀ {x y}, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y
  deg : ∀ v (F : Finset W), F.card < 10 → ∃ w, G.Adj w v ∧ w ∉ F

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable {W : Type*} {G : SimpleGraph W}

set_option maxHeartbeats 2000000 in
/-- No graph of this kind, finite or infinite, is realizable. -/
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
  -- `p u` is not on `l v` when `u ≠ v` are not adjacent
  have str : ∀ {u v}, u ≠ v → ¬ G.Adj u v → (p u).rep ∉ l v := by
    intro u v huv hn hin
    obtain ⟨k, hk1, hk2⟩ := M.ex huv hn
    obtain ⟨a, ha, hak⟩ := deg1 u k
    have hav : a ≠ v := by rintro rfl; exact hn ha.symm
    have hna : ¬ G.Adj a v := fun e => hak (M.uniq huv ha e hk1 hk2)
    obtain ⟨b, hb1, hb2⟩ := M.ex hav hna
    have hbu : u ≠ b := by rintro rfl; exact hn hb2
    exact sq hbu hav (h _ _ ha.symm) (h _ _ hb1) hin (h _ _ hb2)
  -- adjacent vertices are not both on their own lines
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
  -- `m x y` is the common neighbour of `x` and `y`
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
  -- `d` is different from `z2`, `z3` and adjacent to neither
  obtain ⟨e, he, he3⟩ := deg1 z2 z3
  obtain ⟨d, hd, hdF⟩ := M.deg e {z2, m e z3} (lt_of_le_of_lt (Finset.card_le_two) (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdF
  have hd2 : ¬ G.Adj d z2 := fun q => M.tri hd he q
  have hd3 : ¬ G.Adj d z3 := fun q => hdF.2 (mu he3 hd q)
  have hdz2 : d ≠ z2 := hdF.1
  have hdz3 : d ≠ z3 := by rintro rfl; exact M.tri hd he hz.symm
  -- `c`, `w0`, `w1`, `w2`: four neighbours of `d`, adjacent to neither `z2` nor `z3`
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
  -- facts about x = m w z for a neighbour w of d, w ≠ c, z ∈ {z2, z3}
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
    have e : Set.range ![(p z2).rep, (p z3).rep] = {(p z2).rep, (p z3).rep} := by ext z; simp [or_comm]
    rwa [e, Fintype.card_fin] at this
  have A2 : (p z2).rep ∈ A := Submodule.subset_span (by simp)
  have A3 : (p z3).rep ∈ A := Submodule.subset_span (by simp)
  -- no other point `p q` is on the axis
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
  -- three third sides, pairwise adjacent: a triangle
  exact M.tri (D w0 w1 (by simp) (by simp) (Ne.symm wn1.2)).2 (D w1 w2 (by simp) (by simp) (Ne.symm wn2.2.2)).2
    (D w0 w2 (by simp) (by simp) (Ne.symm wn2.2.1)).2

end MoorePlane
