module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# The Hoffman–Singleton graph

The definitions are the same, word for word, as in `Challenge.lean`.
-/

@[expose] public section

namespace MoorePlane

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

/-- `fromRel` changes nothing. -/
theorem hoffmanSingleton_adj : ∀ u v, hoffmanSingleton.Adj u v ↔ adj u v = true := by decide +kernel

end MoorePlane
