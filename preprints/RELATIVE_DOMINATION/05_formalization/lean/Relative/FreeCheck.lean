import Relative.FreeWords
namespace Relative.FreeFive
open Bits Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000

def maxima : List ℕ := [15,46,206,234,237,286,311,315,316,469,470,549,553,556,680,853,1044,1068,1320]
def belowMax := anyW maxima fun s =>
  neg 20 (anyW rows fun x => if s.testBit x.val then 0 else ext x)
theorem dominated : blocked 1 ||| belowMax = full 20 := by decide +kernel

def offD (t Q : Finset C) := 1 ∈ Q ∨ 4 ∈ Q ∨ 3 ∈ t
def offE (t Q : Finset C) := 2 ∈ Q ∨ 3 ∈ Q ∨ 4 ∈ t
def guard (t Q : Finset C) (h : X → Prop) :=
  (0 ∈ Q ∨ ¬h 2 ∨ (offD t Q ∧ offE t Q) ∨
    (offD t Q ∧ ¬h 0) ∨ (offE t Q ∧ ¬h 1)) ∧
  (3 ∈ Q ∨ 4 ∈ Q ∨ ((¬h 9 ∨ 2 ≤ Q.card) ∧
    (¬h 10 ∨ (2 ≤ Q.card ∧ (1 ∈ Q ∨ 0 ∈ t) ∧ (0 ∈ Q ∨ 2 ∈ t)))))

instance (t Q : Finset C) (h : X → Prop) [DecidablePred h] : Decidable (guard t Q h) := by
  unfold guard offD offE
  infer_instance

def slots (n : ℕ) : List (Finset (Fin n)) :=
  ∅ :: (List.finRange n).map fun i => {i}

def upper (s : ℕ) (A : Finset X) (x : X) :=
  (∃ j ∈ A, (base j).testBit x.val = true) ∨ s.testBit x.val = true
instance (s : ℕ) (A : Finset X) : DecidablePred (upper s A) :=
  fun _ => by unfold upper; infer_instance

def handles (s : ℕ) (A : Finset X) (t : Finset C) :=
  (∀ j ∈ A, j.val < 9) → (∀ c ∈ t, c ∉ A.image col) →
    (∀ x, col x ∈ t → upper s A x) →
    ∃ c : C, let Q := insert c (A.image col ∪ t)
             Q.card = A.card + 1 ∧ guard t Q (upper s A) ∧
             (2 ≤ Q.card → 3 ∉ Q → 4 ∉ Q → 0 ∈ Q → 0 ∈ A.image col ∪ t)

instance (s : ℕ) (A : Finset X) (t : Finset C) : Decidable (handles s A t) := by
  unfold handles
  infer_instance

theorem receivers : ∀ s ∈ maxima, ∀ A ∈ slots 11, ∀ t ∈ slots 5, handles s A t :=
  by decide +kernel
end Relative.FreeFive
