import Relative.Six1
import Relative.Six3
import Relative.Six6
import Relative.Six8
import Relative.Six12
import Relative.Six15

namespace Relative.Chip
theorem chosenBounds : ∀ i : Fin 6, (Input.system (Input.chosen i)).Bound 5 := by
  intro i
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound1
  · exact bound3
  · exact bound6
  · exact bound8
  · exact bound12
  · exact bound15

theorem thirteen : ∀ ys ∈ Input.original, (Input.system ys).Bound 5 :=
  Input.sixSuffice chosenBounds

open Finset SimpleGraph

/-- The original models, with arbitrary right graph and relative target set.
The label map may have arbitrarily large fibers. -/
theorem thirteenProduct (ys : List ℕ) (hy : ys ∈ Input.original)
    {V H : Type} [Fintype H] (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (label : V → X ⊕ ℕ)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim (Input.system ys).f (Input.system ys).g (label v) x) :
    5 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.productOfBound _ _ (thirteen ys hy) G J U R label onto hor
end Relative.Chip
