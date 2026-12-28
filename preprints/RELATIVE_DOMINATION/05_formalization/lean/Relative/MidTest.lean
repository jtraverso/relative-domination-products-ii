import Relative.MidForce
import Relative.FlexBound
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation Absorb
abbrev J := Option I
def contact (k : Idx) : J → J → Bool
  | some i,some j => matrix k i j
  | none,none => true
  | _,_ => false
def price (k : Idx) (c : J → C) (s : List I) : List C :=
  allC.filter fun t => decide ((∃ i ∈ s, c (some i) = t) ∨
    ∀ j, c j = t → ∃ i ∈ s, contact k (some i) j = true)
def localTest (k : Idx) (allow : I → Bool) (c : J → C) (z : J) :=
  (c none = 2 ∨ c none = 3) ∧
  (c none = 3 → ∀ i, c i = 3 → i = none) ∧
  (∀ t, (∃ i, ∀ j, c j = t → contact k i j = true) ∨
    ∃ i : I, allow i = true ∧ ∀ j, c j = t → j = none ∨ j = some i) ∧
  (∀ t, t ≠ c none →
    (∃ i, c i = t ∧ ∀ j, contact k i j = true ↔ c j = t) ∨
    (t ≠ 3 ∧ ∀ i, c i = t → ∀ j, c j = t → contact k i j = true)) ∧
  (∀ s ∈ allI.sublists, s.length ≤ 2 →
    (price k c s).length ≤ s.length ∨
    (s.length = 2 ∧ (∃ i ∈ s, c (some i) = 2) ∧ (∀ i ∈ s, c (some i) ≠ 3) ∧
      ∃ j, c j = 2 ∧ ∀ i ∈ s, contact k (some i) j = false)) ∧
  (c z = 2 ∧ (z = none ∨ ∀ j, c j = 2 → contact k z j = true)) ∧
    ∀ i, (c i = 0 ∨ c i = 1) → contact k i z = false ∧ ∀ y, c y = 3 → contact k i y = false

def audit (k : Idx) (allow : I → Bool) (c : J → C) (z : J) :=
  localTest k allow c z ∧
  (∃ i j, ∀ y, y = z ∨ c y = 3 ∨ contact k i y = true ∨ contact k j y = true)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 5000000
instance (k : Idx) (allow : I → Bool) (c : J → C) (z : J) : Decidable (localTest k allow c z) := by
  unfold localTest
  infer_instance
instance (k : Idx) (allow : I → Bool) (c : J → C) (z : J) : Decidable (audit k allow c z) := by
  unfold audit
  infer_instance

def free : I → Bool := fun _ => false
def tags (z : C) (a : Label) : J → C := fun v => Option.elim v z a
end Relative.Packets.Middle
