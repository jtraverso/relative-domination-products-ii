import Relative.Basic
namespace Relative
open Finset
variable {X I J : Type*}

/-- Splitting any subthreshold cover into old and new profiles.
The complement test only uses up to p-1 distinct additions. -/
theorem extensionCriterion (p : ℕ) (base : I → X → Prop) (extra : J → X → Prop) :
    (∀ (A : Finset I) (D : Finset J),
      (∀ x, (∃ i ∈ A, base i x) ∨ ∃ j ∈ D, extra j x) → p ≤ A.card + D.card) ↔
    (∀ D : Finset J, D.card < p → ∀ A : Finset I,
      (∀ x, (∀ j ∈ D, ¬ extra j x) → ∃ i ∈ A, base i x) → p-D.card ≤ A.card) := by
  constructor
  · intro h D _ A cover
    have step := h A D (fun x => by
      by_cases t : ∃ j ∈ D, extra j x
      · exact Or.inr t
      exact Or.inl (cover x fun j hj g => t ⟨j,hj,g⟩))
    omega
  · intro h A D cover
    by_cases t : D.card < p
    · have step := h D t A (fun x f => (cover x).resolve_right
        (fun ⟨j,hj,e⟩ => f j hj e))
      omega
    omega

end Relative
