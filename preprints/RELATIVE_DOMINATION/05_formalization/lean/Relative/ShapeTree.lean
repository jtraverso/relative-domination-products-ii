import Relative.Focus
namespace Relative.ShapeTree
open Three
variable {n : ℕ}
abbrev M (n : ℕ) := Fin n → Fin n → Bool
abbrev Labels (n : ℕ) := Fin n → C
abbrev Order (n : ℕ) := List (Fin n × Fin n)

def Score (P : M n) : Order n → ℕ
  | [] => 0
  | (i,j)::l => (if P i j then 2^l.length else 0) + Score P l

def Bound (L P : M n) := ∀ i j, L i j = true → P i j = true

theorem mono {L P : M n} (s : Bound L P) (l : Order n) : Score L l ≤ Score P l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rcases a with ⟨i,j⟩
    rw [Score,Score]
    apply Nat.add_le_add _ ih
    by_cases d : L i j = true
    · simp [d,s i j d]
    simp [d]

def relabel (P : M n) (f : Fin n → Fin n) : M n := fun i j => P (f i) (f j)
def swap (i j x : Fin n) := if x = i then j else if x = j then i else x
def edge (i j a b : Fin n) : Bool := (i == a && j == b) || (i == b && j == a)
def more (L : M n) (i j : Fin n) : M n := fun a b => L a b || edge i j a b
def less (H : M n) (i j : Fin n) : M n := fun a b => H a b && !(edge i j a b)

def Supply (L : M n) (c : Labels n) (k : C) : Prop :=
  (∃ i, ∀ y, c y = k → L i y = true) ∨ (∃ i j, ∀ y, c y = k → y = i ∨ y = j)
instance (L : M n) (c : Labels n) (k : C) : Decidable (Supply L c k) := by
  unfold Supply;infer_instance

def Shape (L H : M n) (c : Labels n) : Prop :=
  (∀ i k, c i ≠ k → ∃ y, c y = k ∧ H i y = false) ∧
  (∀ i j, c i ≠ c j → ∃ y, c y ≠ c i ∧ c y ≠ c j ∧ H i y = false ∧ H j y = false) ∧
  (∀ k, ∃ i, c i = k ∧ ((∀ y, c y = k → L i y = true) ∨ (∀ y, H i y = true → c y = k)))
instance (L H : M n) (c : Labels n) : Decidable (Shape L H c) := by
  unfold Shape;infer_instance

def Center (L H : M n) (c : Labels n) : Prop :=
  (∀ k, Supply L c k) ∧
  (∃ z, c z = 0 ∧ ∀ y, (c y = 0 → L y z = true) ∧ (H y z = true → c y = 0)) ∧
  (∀ i, c i ≠ 0 → ∀ y, c y = c i → L i y = true) ∧
  (∀ i, c i = 0 → ∀ k, k ≠ 0 → ∃ y, c y = k ∧ H i y = false)
instance (L H : M n) (c : Labels n) : Decidable (Center L H c) := by
  unfold Center;infer_instance

inductive Tree (n : ℕ) where
  | cut (i j : Fin n) (absent present : Tree n)
  | perm (i j : Fin n)
  | join (i j : Fin n)
  | big (i j k : Fin n)
  | color (c : Labels n)
  | either (c d : Labels n)
  | focus (c : Labels n)
  | extra (code : ℕ)

def verify (alt : ℕ → M n → M n → Bool) (o : Order n) (L H : M n) : Tree n → Bool
  | .cut i j a b => verify alt o L (less H i j) a && verify alt o (more L i j) H b
  | .perm i j => decide (Score H o < Score (relabel L (swap i j)) o)
  | .join i j => decide (∀ z, L i z = true ∨ L j z = true)
  | .big i j k => decide (∀ z, L i z = true ∨ z = j ∨ z = k)
  | .color c => decide ((∀ k, Supply L c k) ∧ Shape L H c)
  | .either c d => decide ((∀ k, k ≠ 0 → Supply L c k ∧ Supply L d k) ∧
      (∀ i, c i = 0 → d i ≠ 0) ∧ Shape L H c ∧ Shape L H d)
  | .focus c => decide (Center L H c)

  | .extra code => alt code L H

def run (o : Order n) := verify (fun _ _ _ => false) o

def Initial (i j : Fin n) := i == j
def Any (_ _ : Fin n) := true
