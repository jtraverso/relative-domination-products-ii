import Relative.FlexBound
namespace Relative.Packets.Duo
open Finset ShapeTree Saturation Absorb
abbrev J := Option I
def contact (k : Idx) : J → J → Bool
  | some i,some j => matrix k i j
  | none,none => true
  | _,_ => false
def price (k : Idx) (c : J → C) (s : List I) : List C :=
  allC.filter fun t => decide ((∃ i ∈ s, c (some i) = t) ∨
    ∀ j, c j = t → ∃ i ∈ s, contact k (some i) j = true)
def audit (k : Idx) (a b : I) (c : J → C) (z : J) :=
  (c none = 2 ∨ c none = 3) ∧
  (c none = 3 → ∀ i, c i = 3 → i = none) ∧
  (∀ t, (∃ i, ∀ j, c j = t → contact k i j = true) ∨
    ∃ i : I, i ≠ a ∧ i ≠ b ∧ ∀ j, c j = t → j = none ∨ j = some i) ∧
  (∀ t, t ≠ c none →
    (∃ i, c i = t ∧ ∀ j, contact k i j = true ↔ c j = t) ∨
    (t ≠ 3 ∧ ∀ i, c i = t → ∀ j, c j = t → contact k i j = true)) ∧
  (∀ s ∈ allI.sublists, s.length ≤ 2 →
    (price k c s).length ≤ s.length ∨
    (s.length = 2 ∧ (∃ i ∈ s, c (some i) = 2) ∧ (∀ i ∈ s, c (some i) ≠ 3) ∧
      ∃ j, c j = 2 ∧ ∀ i ∈ s, contact k (some i) j = false)) ∧
  (c z = 2 ∧ (z = none ∨ ∀ j, c j = 2 → contact k z j = true)) ∧
  (∃ i j, ∀ y, y = z ∨ c y = 3 ∨ contact k i y = true ∨ contact k j y = true) ∧
    ∀ i, (c i = 0 ∨ c i = 1) → contact k i z = false ∧ ∀ y, c y = 3 → contact k i y = false

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 5000000
instance (k : Idx) (a b : I) (c : J → C) (z : J) : Decidable (audit k a b c z) := by
  unfold audit
  infer_instance

def squares : J → C := fun v => Option.elim v 3 (Eight.v 0 0 1 1 2 2 1 2)
def stem : J → C := fun v => Option.elim v 2 (Eight.v 2 0 1 3 0 1 3 3)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem audit20 : audit 20 6 7 squares (some 7) := by decide +kernel
theorem audit41 : audit 41 1 2 stem none := by decide +kernel
end Relative.Packets.Duo
