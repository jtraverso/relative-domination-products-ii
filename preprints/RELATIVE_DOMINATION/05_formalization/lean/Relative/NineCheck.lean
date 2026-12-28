import Relative.BlockGuard
namespace Relative.NineCheck
open OneBlock
abbrev V := Fin 9
abbrev M := V → V → Bool
abbrev Mask := V → Bool

def vec {α : Type} (a b c d e f g h i : α) : V → α := fun x => match x.val with
 | 0 => a
 | 1 => b
 | 2 => c
 | 3 => d
 | 4 => e
 | 5 => f
 | 6 => g
 | 7 => h
 | _ => i

def mat (g : V → ℕ) : M := fun i j => (g i).testBit j.val
def tag : V → Color := vec 0 0 0 1 1 2 2 3 3
def edge (G : M) (i : V) (k : Color) := ∀ j, tag j = k → G i j = true
instance (G : M) (i : V) (k : Color) : Decidable (edge G i k) := by unfold edge;infer_instance
def weak (G : M) (i : V) := tag i = 0 ∧ ¬edge G i 0
instance (G : M) (i : V) : Decidable (weak G i) := by unfold weak;infer_instance

def denied (G : M) (s : Mask) := ∃ i j, ∀ z, s z = true ∨ G i z = true ∨ G j z = true
instance (G : M) (s : Mask) : Decidable (denied G s) := by unfold denied;infer_instance
def clash (G : M) (s t : Mask) := ∃ i, ∀ z, s z = true ∨ t z = true ∨ G i z = true
instance (G : M) (s t : Mask) : Decidable (clash G s t) := by unfold clash;infer_instance

def front (k : Color) : Mask := fun z => z == 0 || tag z == k
def back (G : M) (k : Color) (y : V) : Mask :=
  fun z => tag z != 0 && tag z != k && !(G y z)
def room (G : M) (k : Color) (y i : V) : Mask := fun z => back G k y z && !(G i z)

def side (G : M) := (∀ i, tag i ≠ 0 → G i 0 = false) ∧ denied G (front 3) ∧
    ∀ i, tag i ≠ 0 → tag i ≠ 3 → ∀ z, tag z = 3 → G i z = false
instance (G : M) : Decidable (side G) := by unfold side;infer_instance

def rainbow (G : M) (y : V) (k : Color) :=
   ∀ i j, tag i ≠ 0 → tag j ≠ 0 → tag i ≠ tag j → tag i ≠ k → tag j ≠ k →
     ∃ z, tag z = k ∧ G y z = false ∧ G i z = false ∧ G j z = false
instance (G : M) (y : V) (k : Color) : Decidable (rainbow G y k) := by unfold rainbow;infer_instance

def small (G : M) (y : V) (k : Color) :=
    (∃ z, tag z = k ∧ G y z = false) ∧
    (rainbow G y k ∨ (k ≠ 3 ∧ side G)) ∧
    (k ≠ 3 → ∀ i, tag i = 3 → ∃ z, tag z = k ∧ G y z = false ∧ G i z = false)
instance (G : M) (y : V) (k : Color) : Decidable (small G y k) := by unfold small;infer_instance

def protect (G : M) (i : V) := ∃ y, tag y = 0 ∧ G i y = false ∧
    (weak G y → ∀ j, tag j = tag i → denied G (room G (tag i) y j))
instance (G : M) (i : V) : Decidable (protect G i) := by unfold protect;infer_instance

def check (G : M) := edge G 0 0 ∧ (∀ i, tag i ≠ 0 → edge G i (tag i)) ∧
    (∀ y, weak G y → ∀ k, k ≠ 0 → small G y k) ∧
    (∀ i, tag i ≠ 0 → protect G i)
instance (G : M) : Decidable (check G) := by unfold check;infer_instance

def risk (G : M) (k : Color) := k ≠ 0 ∧ ¬denied G (front k) ∧
  ∀ y, tag y = 0 → y ≠ 0 → ¬denied G (back G k y) ∧ ¬clash G (front k) (back G k y)
instance (G : M) (k : Color) : Decidable (risk G k) := by unfold risk;infer_instance
def safe (G : M) := check G ∧ ∀ k, ¬ risk G k
instance (G : M) : Decidable (safe G) := by unfold safe;infer_instance

theorem tags : (∀ k, ∃ i, tag i = k) ∧ tag 0 = 0 ∧
    ∀ i j, tag i = 0 → tag j = 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ v, tag v = 0 → v = 0 ∨ v = i ∨ v = j := by
  refine ⟨?_,?_,?_⟩ <;> decide
end Relative.NineCheck
