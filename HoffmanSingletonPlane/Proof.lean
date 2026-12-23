module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import HoffmanSingletonPlane.Graph

/-!
# No realization over a field: the proof

Points and lines are plain triples `V K`; the last section links them to Mathlib's projective plane.
The line attached to a vertex `v` is written `L v`, and its point `P v`.

1. `no_square`: two different points are never both on two different lines.
2. `Copy.stranger`: so `P u` is not on `L v` when `u` and `v` are different and not adjacent.
3. `Copy.false`: `P 0` or `P 1` is off its own line; by the symmetry `sig` we may take `P 0`.
4. `Copy.false_of_off`: coordinates in which `0` and `5` are in one of two normal forms.
5. `coreA`, `coreB`: the vertices 0, 5, 21, 2 determine 15 more, as intersections and joins.
   Four edges among these 19 vertices are not used by that: 9-42, 40-42, 22-31, 13-28.
6. `caseA`, `caseB`: the equations of those four edges contradict step 2.
-/

set_option maxHeartbeats 1000000
set_option linter.all false

@[expose] public section

namespace HoffmanSingletonPlane

/-- An automorphism of the graph that swaps the adjacent vertices 0 and 1. -/
def sig (u : Fin 50) : Fin 50 := (![1, 0, 4, 3, 2, 6, 5, 9, 8, 7, 11, 10, 14, 13, 12, 16, 15, 19, 18, 17, 21, 20, 24, 23, 22, 26, 25, 29, 28, 27, 46, 45, 49, 48, 47, 41, 40, 44, 43, 42, 36, 35, 39, 38, 37, 31, 30, 34, 33, 32] : Fin 50 → Fin 50) u
theorem sig_adj : ∀ u v, adj u v = true → adj (sig u) (sig v) = true := by decide +kernel
theorem sig_inj : ∀ u v, sig u = sig v → u = v := by decide +kernel

/-! ## Triples -/

@[ext] structure V (K : Type*) where
  x : K
  y : K
  z : K

variable {K : Type*} [Field K]

def dot (a b : V K) : K := a.x*b.x + a.y*b.y + a.z*b.z
def cr (a b : V K) : V K := ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩
def sm (k : K) (a : V K) : V K := ⟨k*a.x, k*a.y, k*a.z⟩
def det (a b c : V K) : K := dot a (cr b c)
/-- Different points (or lines): not multiples of each other, and not zero. -/
def Ind (a b : V K) : Prop :=
  ∀ s t : K, s*a.x + t*b.x = 0 → s*a.y + t*b.y = 0 → s*a.z + t*b.z = 0 → s = 0 ∧ t = 0
/-- `a` is a nonzero multiple of `p`. -/
def Pr (a p : V K) : Prop := ∃ k : K, k ≠ 0 ∧ a = sm k p

theorem Ind.symm {a b : V K} (h : Ind a b) : Ind b a := fun s t h1 h2 h3 =>
  (h t s (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)).symm

theorem Ind.ne {a b : V K} (h : Ind a b) (h0 : a = ⟨0,0,0⟩) : False := by
  subst h0; exact one_ne_zero (h 1 0 (by simp) (by simp) (by simp)).1

theorem Ind.cr_ne {a b : V K} (h : Ind a b) (hx : (cr a b).x = 0) (hy : (cr a b).y = 0)
    (hz : (cr a b).z = 0) : False := by
  simp only [cr] at hx hy hz
  have h1 := h b.x (-a.x) (by ring) (by linear_combination -hz) (by linear_combination hy)
  have h2 := h b.y (-a.y) (by linear_combination hz) (by ring) (by linear_combination -hx)
  have h3 := h b.z (-a.z) (by linear_combination -hy) (by linear_combination hx) (by ring)
  exact h.ne (V.ext (neg_eq_zero.mp h1.2) (neg_eq_zero.mp h2.2) (neg_eq_zero.mp h3.2))

/-- A point on two different lines is their intersection. -/
theorem cross_point {l m a : V K} (h : Ind l m) (h1 : dot a l = 0) (h2 : dot a m = 0) :
    ∃ k : K, a = sm k (cr l m) := by
  simp only [dot] at h1 h2
  by_cases hx : (cr l m).x = 0
  · by_cases hy : (cr l m).y = 0
    · by_cases hz : (cr l m).z = 0
      · exact (h.cr_ne hx hy hz).elim
      · refine ⟨a.z / (cr l m).z, ?_⟩
        ext <;> simp only [sm] <;> rw [div_mul_eq_mul_div, eq_div_iff hz] <;> simp only [cr]
        · linear_combination m.y*h1 - l.y*h2
        · linear_combination l.x*h2 - m.x*h1
    · refine ⟨a.y / (cr l m).y, ?_⟩
      ext <;> simp only [sm] <;> rw [div_mul_eq_mul_div, eq_div_iff hy] <;> simp only [cr]
      · linear_combination l.z*h2 - m.z*h1
      · linear_combination m.x*h1 - l.x*h2
  · refine ⟨a.x / (cr l m).x, ?_⟩
    ext <;> simp only [sm] <;> rw [div_mul_eq_mul_div, eq_div_iff hx] <;> simp only [cr]
    · linear_combination m.z*h1 - l.z*h2
    · linear_combination l.y*h2 - m.y*h1

/-- Two different points are never both on two different lines. -/
theorem no_square {a b l m : V K} (hab : Ind a b) (hlm : Ind l m) (h1 : dot a l = 0)
    (h2 : dot a m = 0) (h3 : dot b l = 0) (h4 : dot b m = 0) : False := by
  obtain ⟨k, hk⟩ := cross_point hlm h1 h2
  obtain ⟨j, hj⟩ := cross_point hlm h3 h4
  have h := hab j (-k) (by rw [hk, hj]; simp only [sm]; ring) (by rw [hk, hj]; simp only [sm]; ring)
    (by rw [hk, hj]; simp only [sm]; ring)
  have hk0 : k = 0 := neg_eq_zero.mp h.2
  exact hab.ne (by rw [hk, hk0]; ext <;> simp [sm])

theorem force {a b l m p q x : V K} (g : K) (hl : Pr a l) (hm : Pr b m) (h : Ind a b)
    (h1 : dot x a = 0) (h2 : dot x b = 0) (hc : cr l m = sm g p) (hx : Ind x q) : Pr x p := by
  obtain ⟨k, hk⟩ := cross_point h h1 h2
  obtain ⟨i, -, rfl⟩ := hl
  obtain ⟨j, -, rfl⟩ := hm
  have e : x = sm (k*i*j*g) p := by
    have hx' := congrArg V.x hc; have hy' := congrArg V.y hc; have hz' := congrArg V.z hc
    rw [hk]; simp only [cr, sm] at hx' hy' hz' ⊢
    ext <;> simp only
    · linear_combination k*i*j*hx'
    · linear_combination k*i*j*hy'
    · linear_combination k*i*j*hz'
  refine ⟨_, fun h0 => hx.ne ?_, e⟩
  rw [e, h0]; ext <;> simp [sm]

theorem Pr.dot_zero {a b p q : V K} (ha : Pr a p) (hb : Pr b q) (h : dot a b = 0) :
    dot p q = 0 := by
  obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, rfl⟩ := hb
  have : i * j * dot p q = 0 := by rw [← h]; simp only [dot, sm]; ring
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hi hj)

theorem Pr.dot_ne {a b p q : V K} (ha : Pr a p) (hb : Pr b q) (h : dot a b ≠ 0) :
    dot p q ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, rfl⟩ := hb
  intro h0; apply h
  have : dot (sm i p) (sm j q) = i * j * dot p q := by simp only [dot, sm]; ring
  rw [this, h0, mul_zero]

/-! ## A realization: every vertex has a point and a line -/

/-- Different points `P v` and different lines `L v`, with `P u` on `L v` when `u`, `v` are adjacent. -/

structure Copy (P L : Fin 50 → V K) : Prop where
  indP : ∀ u v, u ≠ v → Ind (P u) (P v)
  indL : ∀ u v, u ≠ v → Ind (L u) (L v)
  inc : ∀ u v, adj u v = true → dot (P u) (L v) = 0

/-- `P u` is not on `L v` when there is a path `u, a, b, v` with `u ≠ b` and `a ≠ v`. In this graph
there is one whenever `u` and `v` are different and not adjacent. -/
theorem Copy.stranger {P L : Fin 50 → V K} (H : Copy P L) (u v a b : Fin 50)
    (h : (adj u a && adj b a && adj b v && u != b && a != v) = true) :
    dot (P u) (L v) ≠ 0 := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact fun h0 => no_square (H.indP u b h4) (H.indL a v h5) (H.inc _ _ h1) h0 (H.inc _ _ h2)
    (H.inc _ _ h3)

/-! ## The final contradiction, as algebra -/

theorem dot_comm (a b : V K) : dot a b = dot b a := by simp only [dot]; ring

/-- Case A: the equations of the four unused edges (9-42, 40-42, 22-31, 13-28). -/
theorem caseA {K : Type*} [Field K] (c x2 y2 u2 w2 x3 y3 u3 w3 : K)
    (e9 : y2*u2*x3 + c*x2*y3 - x2*u2*y3 + y2 = 0)
    (h1 : y2*u2*x3-x2*u2*y3+u2*y3+y2 = 0)
    (h2 : x2*w2*u3+c*x2*w3-x2*u2*w3+w2 = 0)
    (h3 : c*w2*u3-w2*u3^2+u2*u3*w3+c*w3 = 0)
    (h4 : -c*y2*x3^2+c*x2*x3*y3+c*y2*x3+y3 = 0)
    (h5 : -x2^2*y3*u3-y2^2*x3*w3+x2*y2*x3-x2^2*y3+x2*y3*u3+y2^2*w3-x2*y2-y2*x3+x2*y3+y2 = 0)
    (h6 : c^2*w2^2*y3-c*w2^2*y3*u3+c^2*u2*x3*w3-c*u2^2*x3*w3+c^2*w2-c*u2*w2-c*w2*u3+u2*w2*u3+c*u2*w3-u2^2*w3 = 0)
    (n1 : c ≠ 0) (n2 : y3 ≠ 0) (n3 : w3 ≠ 0) (n4 : y2 ≠ 0) (n5 : u3 + 1 ≠ 0)
    (n6 : y2*x3*u3 + y2*y3*w3 + y2*x3 - x2*y3 + y3 ≠ 0) : False := by
  have hu : u2 = c*x2 := by
    have h : y3 * (c*x2 - u2) = 0 := by linear_combination e9 - h1
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h n2
    · linear_combination -h
  subst hu
  have key : c*y3*w3*y2*(u3+1)*(y2*x3*u3 + y2*y3*w3 + y2*x3 - x2*y3 + y3) = 0 := by
    linear_combination
      (-c*w2*y3^2*x2*x3*u3^2+c*y2*w2*y3*x3^2*u3^2+2*c*y2^2*w3*x2*x3^2+2*c*y2^2*w3*x3^3-2*c*y2^2*w2*x2*x3*u3-c*w2*y3^2*x2*x3*u3-2*c*y2^2*w3*x2*x3*u3+c*y2*w2*y3*x3^2*u3+2*c*y2*x2^2*x3^2*u3+2*c*y2*x2*x3^3*u3+c*y2*y3*w3*x3*u3^2-4*c*y2^2*w3*x2*x3+2*c*y2*y3*w3*x2*x3-4*c*y2^2*w3*x3^2+2*c*y2*y3*w3*x3*u3-2*c*y2*x2^2*x3*u3-4*c*y2*x2*x3^2*u3-2*c*y2*x3^3*u3+2*c*y2^2*w3*x3+c*y2*y3*w3*x3-2*y2^2*w2*x3*u3+2*c*y2*x2*x3*u3+2*c*y2*x3^2*u3+2*y2^2*w3*x3-2*y3*x2*x3*u3-2*y2^2*w3+2*y2*y3*w3-2*y2*x2*x3-2*y3*x2*x3+2*y3*x3*u3+2*y2*x2+2*y2*x3+2*y3*x3-2*y2) * h1 +
      (-c*y2^3*y3*w3*x3*u3-c*y2^2*y3^2*w3*x3*u3-2*c*y2^2*y3*x2^2*x3*u3+2*c*y2^3*x2*x3^2*u3-c*y2*y3^2*x2^2*u3^2-c*y2^2*y3*x3^2*u3^2+c*y2^3*y3*w3*u3-c*y2*y3^2*x2^2*u3-c*y2^2*y3*x2*x3*u3+c*y2*y3^2*x2*x3*u3+4*c*y2^3*x3^2*u3-c*y2^2*y3*x3^2*u3+c*y2*y3^2*x2*u3^2+2*c*y2^2*y3*x2*x3-2*c*y2^3*x3^2-c*y2^2*y3*x2*u3+c*y2*y3^2*x2*u3-4*c*y2^3*x3*u3-c*y2^2*y3*x3*u3-c*y2*y3^2*x3*u3+2*c*y2^3*x3+c*y2^2*y3*u3+2*y2^3*x3*u3-4*y2^2*y3*u3+2*y2^2*y3) * h2 +
      (-c*y2^3*y3*w3*x2*x3-c*y2^2*y3^2*w3*x2*x3-2*c*y2^2*y3*x2^3*x3+2*c*y2^3*x2^2*x3^2-c*y2*y3^2*x2^3*u3-c*y2^2*y3*x2*x3^2*u3+c*y2^3*y3*w3*x2-c*y2*y3^2*x2^3-c*y2^2*y3*x2^2*x3+c*y2*y3^2*x2^2*x3+4*c*y2^3*x2*x3^2-c*y2^2*y3*x2*x3^2+c*y2*y3^2*x2^2*u3-c*y2^2*y3*x2^2+c*y2*y3^2*x2^2-4*c*y2^3*x2*x3-c*y2^2*y3*x2*x3-c*y2*y3^2*x2*x3+c*y2^2*y3*x2+2*y2^3*x2*x3-4*y2^2*y3*x2) * h3 +
      (-c*w2*y3^2*x2^2*u3^2+c*y2*w2*y3*x2*x3*u3^2+2*c*y2^2*w3*x2^2*x3+2*c*y2^2*w3*x2*x3^2+c*y2^2*w2*y3*w3*u3+c*y2^2*y3*w3^2*u3-c*w2*y3^2*x2^2*u3+c*y2*w2*y3*x2*x3*u3+2*c*y2*x2^3*x3*u3+2*c*y2*x2^2*x3^2*u3+c*w2*y3^2*x2*u3^2+c*y2^2*y3*w3^2+2*c*y2*y3*w3*x2^2-6*c*y2^2*w3*x2*x3-2*c*y2^2*w3*x3^2+4*c*y2^2*w2*x2*u3-c*y2*w2*y3*x2*u3+c*w2*y3^2*x2*u3+4*c*y2^2*w3*x2*u3-c*y2*y3*w3*x2*u3-2*c*y2*x2^2*x3*u3-2*c*y2*x2*x3^2*u3+4*c*y2^2*w3*x2-3*c*y2*y3*w3*x2+2*c*y2*x2^3+2*c*y2^2*w3*x3+4*c*y2*x2^2*x3+2*c*y2*x2*x3^2+c*y2*w2*y3*u3+c*y2*y3*w3*u3-2*y2^2*w2*x2*u3+c*y2*y3*w3-4*c*y2*x2^2-2*y2^2*w3*x3-6*c*y2*x2*x3-2*c*y2*x3^2+4*y2^2*w2*u3+2*y2*x2^2*u3-2*y3*x2^2*u3+2*y2*x2*x3*u3-2*y2^2*w2+2*c*y2*x2+2*y2*x2^2-2*y3*x2^2+2*c*y2*x3+4*y2*x2*x3-2*y2*x2*u3+2*y3*x2*u3-2*y2*x3*u3-4*y2*x2+2*y3*x2-4*y2*x3+2*y2) * h4 +
      (-c^2*y2*w2*y3*x2*u3-c^2*y2*y3*w3*x2*u3-c^2*y2*w2*y3*x3*u3-c^2*y2*y3*w3*x3*u3-c^2*y2*y3*w3*x2-c^2*y2*y3*w3*x3+2*c^2*y2*x2^2*x3+4*c^2*y2*x2*x3^2+2*c^2*y2*x3^3-2*c^2*y2*x2*x3-2*c^2*y2*x3^2-c*y2*w2*y3*u3-c*w2*y3^2*u3+4*c*y2*x2*x3+4*c*y2*x3^2-2*c*y2*x3-2*c*y3*x3+2*y2-2*y3) * h5 +
      (0) * h6
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3) n4) n5) n6 key

/-- Case B: the same edges, in the other normal form. -/
theorem caseB {K : Type*} [Field K] (x2 y2 u2 w2 x3 y3 u3 w3 : K)
    (h1 : y2*u2*x3 - x2*u2*y3 + y2*y3 + y2 = 0)
    (h2 : y2*w2*u3 - y2*u2*w3 - u2*u3 - u2 = 0)
    (h3 : -w2*u3 + u2*w3 - u2 - 1 = 0)
    (h4 : -y2*x3 + x2*y3 + y2 + 1 = 0)
    (h5 : y2*u2*x3 - x2*u2*y3 + u2*y3 + y2 = 0)
    (h8 : u2*x3*u3 + 2*w2*y3*u3 - u2*y3*w3 + u2*y3 + w2*u3 - y3*u3 - u2*w3 + u2 = 0)
    (n1 : y2 ≠ 0) (n2 : y3 ≠ 0)
    (n3 : u2*x3*u3 + u2*y3*w3 - w2*u3 + u2*w3 + u3 ≠ 0) : False := by
  have hu : u2 = y2 := by
    have h : y3 * (y2 - u2) = 0 := by linear_combination h1 - h5
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h n2
    · linear_combination -h
  subst hu
  have hy : y3 = -u2 - 2 := by
    have h : u2 * (y3 + u2 + 2) = 0 := by linear_combination h1 + u2 * h4
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h n1
    · linear_combination h
  have hw : u3 = -u2 - 2 := by
    have h : u2 * (u3 + u2 + 2) = 0 := by linear_combination -h2 - u2 * h3
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h n1
    · linear_combination h
  subst hy hw
  apply n3
  linear_combination h8 - 2*(u2+1) * h3

theorem coreA {P L : Fin 50 → V K} (H : Copy P L) (c x2 y2 u2 w2 x3 y3 u3 w3 : K)
    (hc : c ≠ 0)
    (hP0 : Pr (P 0) ⟨0, 0, 1⟩)
    (hL0 : Pr (L 0) ⟨0, 0, 1⟩)
    (hP5 : Pr (P 5) ⟨1, 0, 1⟩)
    (hL5 : Pr (L 5) ⟨c, 0, 1⟩)
    (hP21 : Pr (P 21) ⟨x2, y2, 1⟩)
    (hL21 : Pr (L 21) ⟨u2, w2, 1⟩)
    (hP2 : Pr (P 2) ⟨x3, y3, 1⟩)
    (hL2 : Pr (L 2) ⟨u3, w3, 1⟩)
    : False := by
  have hP1 : Pr (P 1) ⟨-w3, u3, 0⟩ := force (1) hL0 hL2 (H.indL 0 2 (by decide))
    (H.inc 1 0 (by decide)) (H.inc 1 2 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 1 0 (by decide))
  have hL1 : Pr (L 1) ⟨-y3, x3, 0⟩ := force (1) hP0 hP2 (H.indP 0 2 (by decide))
    (by rw [dot_comm]; exact H.inc 0 1 (by decide)) (by rw [dot_comm]; exact H.inc 2 1 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 1 0 (by decide))
  have hP25 : Pr (P 25) ⟨0, 1, 0⟩ := force (c) hL0 hL5 (H.indL 0 5 (by decide))
    (H.inc 25 0 (by decide)) (H.inc 25 5 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 25 0 (by decide))
  have hL25 : Pr (L 25) ⟨0, 1, 0⟩ := force (1) hP0 hP5 (H.indP 0 5 (by decide))
    (by rw [dot_comm]; exact H.inc 0 25 (by decide)) (by rw [dot_comm]; exact H.inc 5 25 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 25 0 (by decide))
  have hP30 : Pr (P 30) ⟨-w2, u2, 0⟩ := force (1) hL0 hL21 (H.indL 0 21 (by decide))
    (H.inc 30 0 (by decide)) (H.inc 30 21 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 30 0 (by decide))
  have hL30 : Pr (L 30) ⟨-y2, x2, 0⟩ := force (1) hP0 hP21 (H.indP 0 21 (by decide))
    (by rw [dot_comm]; exact H.inc 0 30 (by decide)) (by rw [dot_comm]; exact H.inc 21 30 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 30 0 (by decide))
  have hP37 : Pr (P 37) ⟨w3, c-u3, -c*w3⟩ := force (1) hL2 hL5 (H.indL 2 5 (by decide))
    (H.inc 37 2 (by decide)) (H.inc 37 5 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 37 2 (by decide))
  have hL37 : Pr (L 37) ⟨y3, -x3+1, -y3⟩ := force (1) hP2 hP5 (H.indP 2 5 (by decide))
    (by rw [dot_comm]; exact H.inc 2 37 (by decide)) (by rw [dot_comm]; exact H.inc 5 37 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 37 2 (by decide))
  have hP43 : Pr (P 43) ⟨-w2, -c+u2, c*w2⟩ := force (1) hL5 hL21 (H.indL 5 21 (by decide))
    (H.inc 43 5 (by decide)) (H.inc 43 21 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 43 5 (by decide))
  have hL43 : Pr (L 43) ⟨-y2, x2-1, y2⟩ := force (1) hP5 hP21 (H.indP 5 21 (by decide))
    (by rw [dot_comm]; exact H.inc 5 43 (by decide)) (by rw [dot_comm]; exact H.inc 21 43 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 43 5 (by decide))
  have hP3 : Pr (P 3) ⟨y2*w3-x2+1, -y2*u3-y2, x2*u3+y2*w3-u3⟩ := force (1) hL2 hL43 (H.indL 2 43 (by decide))
    (H.inc 3 2 (by decide)) (H.inc 3 43 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 3 2 (by decide))
  have hL3 : Pr (L 3) ⟨c*w2*y3+c-u2, -c*w2*x3-w2, -c*x3+u2*x3+w2*y3⟩ := force (1) hP2 hP43 (H.indP 2 43 (by decide))
    (by rw [dot_comm]; exact H.inc 2 3 (by decide)) (by rw [dot_comm]; exact H.inc 43 3 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 3 2 (by decide))
  have hP9 : Pr (P 9) ⟨-x2, -y2, c*x2⟩ := force (1) hL5 hL30 (H.indL 5 30 (by decide))
    (H.inc 9 5 (by decide)) (H.inc 9 30 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 9 5 (by decide))
  have hL9 : Pr (L 9) ⟨-u2, -w2, u2⟩ := force (1) hP5 hP30 (H.indP 5 30 (by decide))
    (by rw [dot_comm]; exact H.inc 5 9 (by decide)) (by rw [dot_comm]; exact H.inc 30 9 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 9 5 (by decide))
  have hP20 : Pr (P 20) ⟨-1, 0, u2⟩ := force (1) hL21 hL25 (H.indL 21 25 (by decide))
    (H.inc 20 21 (by decide)) (H.inc 20 25 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 20 21 (by decide))
  have hL20 : Pr (L 20) ⟨-1, 0, x2⟩ := force (1) hP21 hP25 (H.indP 21 25 (by decide))
    (by rw [dot_comm]; exact H.inc 21 20 (by decide)) (by rw [dot_comm]; exact H.inc 25 20 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 20 21 (by decide))
  have hP31 : Pr (P 31) ⟨-x3, -y3, c*x3⟩ := force (1) hL5 hL1 (H.indL 5 1 (by decide))
    (H.inc 31 5 (by decide)) (H.inc 31 1 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 31 5 (by decide))
  have hL31 : Pr (L 31) ⟨-u3, -w3, u3⟩ := force (1) hP5 hP1 (H.indP 5 1 (by decide))
    (by rw [dot_comm]; exact H.inc 5 31 (by decide)) (by rw [dot_comm]; exact H.inc 1 31 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 31 5 (by decide))
  have hP35 : Pr (P 35) ⟨x3-1, y3, 0⟩ := force (1) hL0 hL37 (H.indL 0 37 (by decide))
    (H.inc 35 0 (by decide)) (H.inc 35 37 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 35 0 (by decide))
  have hL35 : Pr (L 35) ⟨-c+u3, w3, 0⟩ := force (1) hP0 hP37 (H.indP 0 37 (by decide))
    (by rw [dot_comm]; exact H.inc 0 35 (by decide)) (by rw [dot_comm]; exact H.inc 37 35 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 35 0 (by decide))
  have hP40 : Pr (P 40) ⟨-x2+1, -y2, 0⟩ := force (1) hL0 hL43 (H.indL 0 43 (by decide))
    (H.inc 40 0 (by decide)) (H.inc 40 43 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 40 0 (by decide))
  have hL40 : Pr (L 40) ⟨c-u2, -w2, 0⟩ := force (1) hP0 hP43 (H.indP 0 43 (by decide))
    (by rw [dot_comm]; exact H.inc 0 40 (by decide)) (by rw [dot_comm]; exact H.inc 43 40 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 40 0 (by decide))
  have hP13 : Pr (P 13) ⟨-x2*y3, -y2*y3, y2*x3-x2*y3-y2⟩ := force (1) hL30 hL37 (H.indL 30 37 (by decide))
    (H.inc 13 30 (by decide)) (H.inc 13 37 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 13 30 (by decide))
  have hL13 : Pr (L 13) ⟨-c*u2*w3, -c*w2*w3, -c*w2+w2*u3-u2*w3⟩ := force (1) hP30 hP37 (H.indP 30 37 (by decide))
    (by rw [dot_comm]; exact H.inc 30 13 (by decide)) (by rw [dot_comm]; exact H.inc 37 13 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 13 30 (by decide))
  have hP22 : Pr (P 22) ⟨-w3, -c+u3, c*w2-w2*u3+u2*w3⟩ := force (1) hL21 hL35 (H.indL 21 35 (by decide))
    (H.inc 22 21 (by decide)) (H.inc 22 35 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 22 21 (by decide))
  have hL22 : Pr (L 22) ⟨-y3, x3-1, -y2*x3+x2*y3+y2⟩ := force (1) hP21 hP35 (H.indP 21 35 (by decide))
    (by rw [dot_comm]; exact H.inc 21 22 (by decide)) (by rw [dot_comm]; exact H.inc 35 22 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 22 21 (by decide))
  have hP42 : Pr (P 42) ⟨x2*w3, -x2*u3-1, w3⟩ := force (1) hL2 hL20 (H.indL 2 20 (by decide))
    (H.inc 42 2 (by decide)) (H.inc 42 20 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 42 2 (by decide))
  have hL42 : Pr (L 42) ⟨u2*y3, -u2*x3-1, y3⟩ := force (1) hP2 hP20 (H.indP 2 20 (by decide))
    (by rw [dot_comm]; exact H.inc 2 42 (by decide)) (by rw [dot_comm]; exact H.inc 20 42 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 42 2 (by decide))
  have hP28 : Pr (P 28) ⟨-c*x3+u2*x3+w2*y3, 0, -c*w2*y3-c+u2⟩ := force (1) hL25 hL3 (H.indL 25 3 (by decide))
    (H.inc 28 25 (by decide)) (H.inc 28 3 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 28 25 (by decide))
  have hL28 : Pr (L 28) ⟨x2*u3+y2*w3-u3, 0, -y2*w3+x2-1⟩ := force (1) hP25 hP3 (H.indP 25 3 (by decide))
    (by rw [dot_comm]; exact H.inc 25 28 (by decide)) (by rw [dot_comm]; exact H.inc 3 28 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 28 25 (by decide))
  have e1 := hP9.dot_zero hL42 (H.inc 9 42 (by decide))
  have e2 := hP42.dot_zero hL9 (H.inc 42 9 (by decide))
  have e3 := hP22.dot_zero hL31 (H.inc 22 31 (by decide))
  have e4 := hP31.dot_zero hL22 (H.inc 31 22 (by decide))
  have e5 := hP40.dot_zero hL42 (H.inc 40 42 (by decide))
  have e6 := hP42.dot_zero hL40 (H.inc 42 40 (by decide))
  have e7 := hP13.dot_zero hL28 (H.inc 13 28 (by decide))
  have e8 := hP28.dot_zero hL13 (H.inc 28 13 (by decide))
  have m1 := hP0.dot_ne hL42 (H.stranger 0 42 1 2 (by decide))
  have m2 := hP1.dot_ne hL20 (H.stranger 1 20 0 25 (by decide))
  have m3 := hP0.dot_ne hL43 (H.stranger 0 43 1 41 (by decide))
  have m4 := hP5.dot_ne hL2 (H.stranger 5 2 6 32 (by decide))
  have m5 := hP3.dot_ne hL1 (H.stranger 3 1 4 0 (by decide))
  simp only [dot] at e1 e2 e3 e4 e5 e6 e7 e8 m1 m2 m3 m4 m5
  exact caseA c x2 y2 u2 w2 x3 y3 u3 w3 (by linear_combination e1) (by linear_combination e5)
    (by linear_combination e6) (by linear_combination e3) (by linear_combination e4)
    (by linear_combination e7) (by linear_combination e8) hc
    (fun h => m1 (by linear_combination (1) * h)) (fun h => m2 (by linear_combination (1) * h)) (fun h => m3 (by linear_combination (1) * h))
    (fun h => m4 (by linear_combination (1) * h)) (fun h => m5 (by linear_combination (-1) * h))

theorem coreB {P L : Fin 50 → V K} (H : Copy P L) (x2 y2 u2 w2 x3 y3 u3 w3 : K)
    (hP0 : Pr (P 0) ⟨0, 0, 1⟩)
    (hL0 : Pr (L 0) ⟨0, 0, 1⟩)
    (hP5 : Pr (P 5) ⟨1, 0, 1⟩)
    (hL5 : Pr (L 5) ⟨0, 1, 1⟩)
    (hP21 : Pr (P 21) ⟨x2, y2, 1⟩)
    (hL21 : Pr (L 21) ⟨u2, w2, 1⟩)
    (hP2 : Pr (P 2) ⟨x3, y3, 1⟩)
    (hL2 : Pr (L 2) ⟨u3, w3, 1⟩)
    : False := by
  have hP1 : Pr (P 1) ⟨-w3, u3, 0⟩ := force (1) hL0 hL2 (H.indL 0 2 (by decide))
    (H.inc 1 0 (by decide)) (H.inc 1 2 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 1 0 (by decide))
  have hL1 : Pr (L 1) ⟨-y3, x3, 0⟩ := force (1) hP0 hP2 (H.indP 0 2 (by decide))
    (by rw [dot_comm]; exact H.inc 0 1 (by decide)) (by rw [dot_comm]; exact H.inc 2 1 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 1 0 (by decide))
  have hP25 : Pr (P 25) ⟨-1, 0, 0⟩ := force (1) hL0 hL5 (H.indL 0 5 (by decide))
    (H.inc 25 0 (by decide)) (H.inc 25 5 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 25 0 (by decide))
  have hL25 : Pr (L 25) ⟨0, 1, 0⟩ := force (1) hP0 hP5 (H.indP 0 5 (by decide))
    (by rw [dot_comm]; exact H.inc 0 25 (by decide)) (by rw [dot_comm]; exact H.inc 5 25 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 25 0 (by decide))
  have hP30 : Pr (P 30) ⟨-w2, u2, 0⟩ := force (1) hL0 hL21 (H.indL 0 21 (by decide))
    (H.inc 30 0 (by decide)) (H.inc 30 21 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 30 0 (by decide))
  have hL30 : Pr (L 30) ⟨-y2, x2, 0⟩ := force (1) hP0 hP21 (H.indP 0 21 (by decide))
    (by rw [dot_comm]; exact H.inc 0 30 (by decide)) (by rw [dot_comm]; exact H.inc 21 30 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 30 0 (by decide))
  have hP37 : Pr (P 37) ⟨w3-1, -u3, u3⟩ := force (1) hL2 hL5 (H.indL 2 5 (by decide))
    (H.inc 37 2 (by decide)) (H.inc 37 5 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 37 2 (by decide))
  have hL37 : Pr (L 37) ⟨y3, -x3+1, -y3⟩ := force (1) hP2 hP5 (H.indP 2 5 (by decide))
    (by rw [dot_comm]; exact H.inc 2 37 (by decide)) (by rw [dot_comm]; exact H.inc 5 37 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 37 2 (by decide))
  have hP43 : Pr (P 43) ⟨-w2+1, u2, -u2⟩ := force (1) hL5 hL21 (H.indL 5 21 (by decide))
    (H.inc 43 5 (by decide)) (H.inc 43 21 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 43 5 (by decide))
  have hL43 : Pr (L 43) ⟨-y2, x2-1, y2⟩ := force (1) hP5 hP21 (H.indP 5 21 (by decide))
    (by rw [dot_comm]; exact H.inc 5 43 (by decide)) (by rw [dot_comm]; exact H.inc 21 43 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 43 5 (by decide))
  have hP3 : Pr (P 3) ⟨y2*w3-x2+1, -y2*u3-y2, x2*u3+y2*w3-u3⟩ := force (1) hL2 hL43 (H.indL 2 43 (by decide))
    (H.inc 3 2 (by decide)) (H.inc 3 43 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 3 2 (by decide))
  have hL3 : Pr (L 3) ⟨-u2*y3-u2, u2*x3-w2+1, u2*x3+w2*y3-y3⟩ := force (1) hP2 hP43 (H.indP 2 43 (by decide))
    (by rw [dot_comm]; exact H.inc 2 3 (by decide)) (by rw [dot_comm]; exact H.inc 43 3 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 3 2 (by decide))
  have hP9 : Pr (P 9) ⟨-x2, -y2, y2⟩ := force (1) hL5 hL30 (H.indL 5 30 (by decide))
    (H.inc 9 5 (by decide)) (H.inc 9 30 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 9 5 (by decide))
  have hL9 : Pr (L 9) ⟨-u2, -w2, u2⟩ := force (1) hP5 hP30 (H.indP 5 30 (by decide))
    (by rw [dot_comm]; exact H.inc 5 9 (by decide)) (by rw [dot_comm]; exact H.inc 30 9 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 9 5 (by decide))
  have hP20 : Pr (P 20) ⟨-1, 0, u2⟩ := force (1) hL21 hL25 (H.indL 21 25 (by decide))
    (H.inc 20 21 (by decide)) (H.inc 20 25 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 20 21 (by decide))
  have hL20 : Pr (L 20) ⟨0, -1, y2⟩ := force (1) hP21 hP25 (H.indP 21 25 (by decide))
    (by rw [dot_comm]; exact H.inc 21 20 (by decide)) (by rw [dot_comm]; exact H.inc 25 20 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 20 21 (by decide))
  have hP31 : Pr (P 31) ⟨-x3, -y3, y3⟩ := force (1) hL5 hL1 (H.indL 5 1 (by decide))
    (H.inc 31 5 (by decide)) (H.inc 31 1 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 31 5 (by decide))
  have hL31 : Pr (L 31) ⟨-u3, -w3, u3⟩ := force (1) hP5 hP1 (H.indP 5 1 (by decide))
    (by rw [dot_comm]; exact H.inc 5 31 (by decide)) (by rw [dot_comm]; exact H.inc 1 31 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 31 5 (by decide))
  have hP35 : Pr (P 35) ⟨x3-1, y3, 0⟩ := force (1) hL0 hL37 (H.indL 0 37 (by decide))
    (H.inc 35 0 (by decide)) (H.inc 35 37 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 35 0 (by decide))
  have hL35 : Pr (L 35) ⟨u3, w3-1, 0⟩ := force (1) hP0 hP37 (H.indP 0 37 (by decide))
    (by rw [dot_comm]; exact H.inc 0 35 (by decide)) (by rw [dot_comm]; exact H.inc 37 35 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 35 0 (by decide))
  have hP40 : Pr (P 40) ⟨-x2+1, -y2, 0⟩ := force (1) hL0 hL43 (H.indL 0 43 (by decide))
    (H.inc 40 0 (by decide)) (H.inc 40 43 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 40 0 (by decide))
  have hL40 : Pr (L 40) ⟨-u2, -w2+1, 0⟩ := force (1) hP0 hP43 (H.indP 0 43 (by decide))
    (by rw [dot_comm]; exact H.inc 0 40 (by decide)) (by rw [dot_comm]; exact H.inc 43 40 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 40 0 (by decide))
  have hP13 : Pr (P 13) ⟨-x2*y3, -y2*y3, y2*x3-x2*y3-y2⟩ := force (1) hL30 hL37 (H.indL 30 37 (by decide))
    (H.inc 13 30 (by decide)) (H.inc 13 37 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 13 30 (by decide))
  have hL13 : Pr (L 13) ⟨u2*u3, w2*u3, w2*u3-u2*w3+u2⟩ := force (1) hP30 hP37 (H.indP 30 37 (by decide))
    (by rw [dot_comm]; exact H.inc 30 13 (by decide)) (by rw [dot_comm]; exact H.inc 37 13 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 13 30 (by decide))
  have hP22 : Pr (P 22) ⟨-w3+1, u3, -w2*u3+u2*w3-u2⟩ := force (1) hL21 hL35 (H.indL 21 35 (by decide))
    (H.inc 22 21 (by decide)) (H.inc 22 35 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 22 21 (by decide))
  have hL22 : Pr (L 22) ⟨-y3, x3-1, -y2*x3+x2*y3+y2⟩ := force (1) hP21 hP35 (H.indP 21 35 (by decide))
    (by rw [dot_comm]; exact H.inc 21 22 (by decide)) (by rw [dot_comm]; exact H.inc 35 22 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 22 21 (by decide))
  have hP42 : Pr (P 42) ⟨y2*w3+1, -y2*u3, -u3⟩ := force (1) hL2 hL20 (H.indL 2 20 (by decide))
    (H.inc 42 2 (by decide)) (H.inc 42 20 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 42 2 (by decide))
  have hL42 : Pr (L 42) ⟨u2*y3, -u2*x3-1, y3⟩ := force (1) hP2 hP20 (H.indP 2 20 (by decide))
    (by rw [dot_comm]; exact H.inc 2 42 (by decide)) (by rw [dot_comm]; exact H.inc 20 42 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 42 2 (by decide))
  have hP28 : Pr (P 28) ⟨u2*x3+w2*y3-y3, 0, u2*y3+u2⟩ := force (1) hL25 hL3 (H.indL 25 3 (by decide))
    (H.inc 28 25 (by decide)) (H.inc 28 3 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indP 28 25 (by decide))
  have hL28 : Pr (L 28) ⟨0, x2*u3+y2*w3-u3, y2*u3+y2⟩ := force (1) hP25 hP3 (H.indP 25 3 (by decide))
    (by rw [dot_comm]; exact H.inc 25 28 (by decide)) (by rw [dot_comm]; exact H.inc 3 28 (by decide))
    (by ext <;> simp only [cr, sm] <;> ring) (H.indL 28 25 (by decide))
  have e1 := hP9.dot_zero hL42 (H.inc 9 42 (by decide))
  have e2 := hP42.dot_zero hL9 (H.inc 42 9 (by decide))
  have e3 := hP22.dot_zero hL31 (H.inc 22 31 (by decide))
  have e4 := hP31.dot_zero hL22 (H.inc 31 22 (by decide))
  have e5 := hP40.dot_zero hL42 (H.inc 40 42 (by decide))
  have e6 := hP42.dot_zero hL40 (H.inc 42 40 (by decide))
  have e7 := hP13.dot_zero hL28 (H.inc 13 28 (by decide))
  have e8 := hP28.dot_zero hL13 (H.inc 28 13 (by decide))
  have m1 := hP0.dot_ne hL42 (H.stranger 0 42 1 2 (by decide))
  have m2 := hP0.dot_ne hL31 (H.stranger 0 31 4 34 (by decide))
  have m3 := hP0.dot_ne hL43 (H.stranger 0 43 1 41 (by decide))
  have m4 := hP0.dot_ne hL9 (H.stranger 0 9 1 36 (by decide))
  have m5 := hP1.dot_ne hL3 (H.stranger 1 3 0 4 (by decide))
  simp only [dot] at e1 e2 e3 e4 e5 e6 e7 e8 m1 m2 m3 m4 m5
  have n1 : y3 ≠ 0 := fun h => m1 (by linear_combination h)
  have n2 : u3 ≠ 0 := fun h => m2 (by linear_combination h)
  have n3 : y2 ≠ 0 := fun h => m3 (by linear_combination h)
  have n4 : u2 ≠ 0 := fun h => m4 (by linear_combination h)
  refine caseB x2 y2 u2 w2 x3 y3 u3 w3 (by linear_combination e1) (by linear_combination e2)
    (mul_left_cancel₀ n2 (by linear_combination e3)) (mul_left_cancel₀ n1 (by linear_combination e4))
    (by linear_combination e5) (mul_left_cancel₀ n4 (by linear_combination e8)) n3 n1
    (fun h => m5 (by linear_combination h))

/-! ## Coordinates for the first four vertices -/

def toP (e1 e2 e3 a : V K) : V K := ⟨det a e2 e3, det e1 a e3, det e1 e2 a⟩
def toL (e1 e2 e3 a : V K) : V K := ⟨dot e1 a, dot e2 a, dot e3 a⟩

theorem dot_to (e1 e2 e3 a b : V K) :
    dot (toP e1 e2 e3 a) (toL e1 e2 e3 b) = det e1 e2 e3 * dot a b := by
  simp only [dot, toP, toL, det, cr]; ring

/-- A change of coordinates turns a realization into a realization. -/
theorem Copy.change {P L : Fin 50 → V K} (H : Copy P L) (e1 e2 e3 : V K) (hd : det e1 e2 e3 ≠ 0) :
    Copy (fun u => toP e1 e2 e3 (P u)) (fun u => toL e1 e2 e3 (L u)) where
  indP u v h s t h1 h2 h3 := by
    simp only [toP, det, dot, cr] at h1 h2 h3 hd
    refine H.indP u v h s t ?_ ?_ ?_ <;> refine (mul_eq_zero.mp ?_).resolve_left hd
    · linear_combination e1.x*h1 + e2.x*h2 + e3.x*h3
    · linear_combination e1.y*h1 + e2.y*h2 + e3.y*h3
    · linear_combination e1.z*h1 + e2.z*h2 + e3.z*h3
  indL u v h s t h1 h2 h3 := by
    simp only [toL, det, dot, cr] at h1 h2 h3 hd
    refine H.indL u v h s t ?_ ?_ ?_ <;> refine (mul_eq_zero.mp ?_).resolve_left hd
    · linear_combination (e2.y*e3.z-e2.z*e3.y)*h1 + (e3.y*e1.z-e3.z*e1.y)*h2 + (e1.y*e2.z-e1.z*e2.y)*h3
    · linear_combination (e2.z*e3.x-e2.x*e3.z)*h1 + (e3.z*e1.x-e3.x*e1.z)*h2 + (e1.z*e2.x-e1.x*e2.z)*h3
    · linear_combination (e2.x*e3.y-e2.y*e3.x)*h1 + (e3.x*e1.y-e3.y*e1.x)*h2 + (e1.x*e2.y-e1.y*e2.x)*h3
  inc u v h := by rw [dot_to, H.inc u v h, mul_zero]

theorem Pr.affine {a : V K} (h : a.z ≠ 0) : Pr a ⟨a.x/a.z, a.y/a.z, 1⟩ :=
  ⟨a.z, h, by ext <;> simp only [sm] <;> field_simp⟩

/-- Once 0 and 5 are in normal form, 21 and 2 have affine coordinates, and `coreA`, `coreB` apply. -/
theorem Copy.finish {P L : Fin 50 → V K} (H : Copy P L)
    (hP0 : Pr (P 0) ⟨0,0,1⟩) (hL0 : Pr (L 0) ⟨0,0,1⟩) (hP5 : Pr (P 5) ⟨1,0,1⟩)
    (hL5 : (∃ c, c ≠ 0 ∧ Pr (L 5) ⟨c,0,1⟩) ∨ Pr (L 5) ⟨0,1,1⟩) : False := by
  have zP : ∀ a, dot (P a) (L 0) ≠ 0 → (P a).z ≠ 0 := by
    intro a h h0; obtain ⟨k, -, e⟩ := hL0; apply h; rw [e]; simp [dot, sm, h0]
  have zL : ∀ a, dot (P 0) (L a) ≠ 0 → (L a).z ≠ 0 := by
    intro a h h0; obtain ⟨k, -, e⟩ := hP0; apply h; rw [e]; simp [dot, sm, h0]
  have hP21 := Pr.affine (zP 21 (H.stranger 21 0 20 25 (by decide)))
  have hL21 := Pr.affine (zL 21 (H.stranger 0 21 1 26 (by decide)))
  have hP2 := Pr.affine (zP 2 (H.stranger 2 0 3 4 (by decide)))
  have hL2 := Pr.affine (zL 2 (H.stranger 0 2 4 3 (by decide)))
  rcases hL5 with ⟨c, hc, hL5⟩ | hL5
  · exact coreA H c _ _ _ _ _ _ _ _ hc hP0 hL0 hP5 hL5 hP21 hL21 hP2 hL2
  · exact coreB H _ _ _ _ _ _ _ _ hP0 hL0 hP5 hL5 hP21 hL21 hP2 hL2

/-- There is no realization in which `P 0` is off `L 0`. -/
theorem Copy.false_of_off {P L : Fin 50 → V K} (H : Copy P L) (h00 : dot (P 0) (L 0) ≠ 0) :
    False := by
  have h50 := H.stranger 5 0 6 45 (by decide)
  have h05 := H.stranger 0 5 1 31 (by decide)
  set p := P 0 with hp
  set l := L 0 with hl
  set q := P 5 with hq
  set m := L 5 with hm
  -- e1 is on the line L 0, and P 5 is a multiple of e1 + P 0
  let e1 : V K := ⟨dot p l*q.x/dot q l - p.x, dot p l*q.y/dot q l - p.y, dot p l*q.z/dot q l - p.z⟩
  have he : dot e1 l = 0 := by
    have : dot e1 l = dot p l * dot q l / dot q l - dot p l := by simp only [e1, dot]; ring
    rw [this, mul_div_assoc, div_self h50]; ring
  have hqx : q.x = dot q l / dot p l * (e1.x + p.x) := by simp only [e1]; field_simp; ring
  have hqy : q.y = dot q l / dot p l * (e1.y + p.y) := by simp only [e1]; field_simp; ring
  have hqz : q.z = dot q l / dot p l * (e1.z + p.z) := by simp only [e1]; field_simp; ring
  have he' : e1.x*l.x + e1.y*l.y + e1.z*l.z = 0 := he
  have key : ∀ e2 : V K, det e1 e2 p ≠ 0 → dot e2 l = 0 →
      ((dot e1 m ≠ 0 ∧ dot e2 m = 0) ∨ (dot e1 m = 0 ∧ dot e2 m = dot p m)) → False := by
    intro e2 hd h2 hor
    refine (H.change e1 e2 p hd).finish ?_ ?_ ?_ ?_
    · refine ⟨det e1 e2 p, hd, ?_⟩
      ext <;> simp only [toP, sm, det, dot, cr, ← hp] <;> ring
    · refine ⟨dot p l, h00, ?_⟩
      ext <;> simp only [toL, sm, ← hl, he, h2] <;> ring
    · refine ⟨dot q l / dot p l * det e1 e2 p, mul_ne_zero (div_ne_zero h50 h00) hd, ?_⟩
      show toP e1 e2 p q = _
      have : q = ⟨dot q l / dot p l * (e1.x + p.x), dot q l / dot p l * (e1.y + p.y),
        dot q l / dot p l * (e1.z + p.z)⟩ := V.ext hqx hqy hqz
      generalize dot q l / dot p l = r at this ⊢
      rw [this]
      ext <;> simp only [toP, sm, det, dot, cr] <;> ring
    · rcases hor with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · refine Or.inl ⟨dot e1 m / dot p m, div_ne_zero h1 h05, dot p m, h05, ?_⟩
        ext <;> simp only [toL, sm, ← hm, h3]
        · field_simp
        · ring
        · ring
      · refine Or.inr ⟨dot p m, h05, ?_⟩
        ext <;> simp only [toL, sm, ← hm, h1, h3] <;> ring
  by_cases h1 : dot e1 m = 0
  · -- case B
    have hi : Ind l m := H.indL 0 5 (by decide)
    obtain ⟨k, hk⟩ := cross_point hi he h1
    have hk0 : k ≠ 0 := by
      intro h0
      have hx : e1.x = 0 := by rw [hk, h0]; simp [sm]
      have hy : e1.y = 0 := by rw [hk, h0]; simp [sm]
      have hz : e1.z = 0 := by rw [hk, h0]; simp [sm]
      rw [hx] at hqx; rw [hy] at hqy; rw [hz] at hqz
      have := H.indP 5 0 (by decide) 1 (-(dot q l / dot p l))
        (by rw [← hq, ← hp]; linear_combination hqx) (by rw [← hq, ← hp]; linear_combination hqy)
        (by rw [← hq, ← hp]; linear_combination hqz)
      exact one_ne_zero this.1
    have hw : ∃ w : V K, dot w (cr l m) ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hi.cr_ne (by simpa [dot] using hcon ⟨1,0,0⟩) (by simpa [dot] using hcon ⟨0,1,0⟩)
        (by simpa [dot] using hcon ⟨0,0,1⟩)
    obtain ⟨w, hw⟩ := hw
    have e2m : dot (cr l w) m = -dot w (cr l m) := by simp only [dot, cr]; ring
    have hs : dot p m / dot (cr l w) m ≠ 0 := div_ne_zero h05 (by rw [e2m]; exact neg_ne_zero.mpr hw)
    refine key (sm (dot p m / dot (cr l w) m) (cr l w)) ?_ ?_ (Or.inr ⟨h1, ?_⟩)
    · have : det e1 (sm (dot p m / dot (cr l w) m) (cr l w)) p
          = (dot p m / dot (cr l w) m) * (dot p l * (k * dot w (cr l m))) := by
        generalize dot p m / dot (cr l w) m = r
        have e : det e1 (sm r (cr l w)) p = r * (dot p l * dot e1 w - dot e1 l * dot p w) := by
          simp only [det, dot, cr, sm]; ring
        have e' : dot e1 w = k * dot w (cr l m) := by rw [hk]; simp only [dot, sm]; ring
        rw [e, he, e']; ring
      rw [this]
      exact mul_ne_zero hs (mul_ne_zero h00 (mul_ne_zero hk0 hw))
    · simp only [dot, cr, sm]; ring
    · have : dot (sm (dot p m / dot (cr l w) m) (cr l w)) m
          = dot p m / dot (cr l w) m * dot (cr l w) m := by simp only [dot, sm]; ring
      rw [this, div_mul_cancel₀]; rw [e2m]; exact neg_ne_zero.mpr hw
  · -- case A
    refine key (cr l m) ?_ (by simp only [dot, cr]; ring) (Or.inl ⟨h1, by simp only [dot, cr]; ring⟩)
    have : det e1 (cr l m) p = dot p l * dot e1 m - dot e1 l * dot p m := by
      simp only [det, dot, cr]; ring
    rw [this, he, zero_mul, sub_zero]
    exact mul_ne_zero h00 h1

/-- There is no realization: `P 0` or `P 1` is off its own line, and `sig` swaps the two. -/
theorem Copy.false {P L : Fin 50 → V K} (H : Copy P L) : False := by
  by_cases h0 : dot (P 0) (L 0) = 0
  · by_cases h1 : dot (P 1) (L 1) = 0
    · exact no_square (H.indP 0 1 (by decide)) (H.indL 0 1 (by decide)) h0 (H.inc 0 1 (by decide))
        (H.inc 1 0 (by decide)) h1
    · have H' : Copy (fun u => P (sig u)) (fun u => L (sig u)) :=
        ⟨fun u v h => H.indP _ _ fun e => h (sig_inj u v e),
         fun u v h => H.indL _ _ fun e => h (sig_inj u v e),
         fun u v h => H.inc _ _ (sig_adj u v h)⟩
      exact H'.false_of_off h1
  · exact H.false_of_off h0

/-! ## Mathlib's projective plane -/

open Projectivization
open scoped LinearAlgebra.Projectivization

abbrev Pt (K : Type*) [Field K] := ℙ K (Fin 3 → K)

def ofFun (a : Fin 3 → K) : V K := ⟨a 0, a 1, a 2⟩

theorem ind_of_ne {x y : Pt K} (h : x ≠ y) : Ind (ofFun x.rep) (ofFun y.rep) := by
  intro s t h1 h2 h3
  have hv : s • x.rep + t • y.rep = 0 := by
    funext i; fin_cases i
    · simpa [ofFun] using h1
    · simpa [ofFun] using h2
    · simpa [ofFun] using h3
  by_cases ht : t = 0
  · subst ht
    have h0 : s • x.rep = 0 := by simpa using hv
    exact ⟨(smul_eq_zero.mp h0).resolve_right x.rep_nonzero, rfl⟩
  · exfalso; apply h
    have hy : y.rep = (-s / t) • x.rep := by
      have : t • y.rep = (-s) • x.rep := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hv
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [← mk_rep x, ← mk_rep y, mk_eq_mk_iff' K _ _ x.rep_nonzero y.rep_nonzero]
    have hs : -s / t ≠ 0 := fun h0 => y.rep_nonzero (by rw [hy, h0, zero_smul])
    exact ⟨(-s / t)⁻¹, by rw [hy, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

theorem dot_of_orthogonal {x y : Pt K} (h : orthogonal x y) :
    dot (ofFun x.rep) (ofFun y.rep) = 0 := by
  rw [← mk_rep x, ← mk_rep y, orthogonal_mk x.rep_nonzero y.rep_nonzero] at h
  simpa [dot, ofFun, dotProduct, Fin.sum_univ_three] using h

end HoffmanSingletonPlane
