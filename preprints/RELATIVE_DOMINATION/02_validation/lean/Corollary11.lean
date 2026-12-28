import PaperII

-- Standalone check of the two lists in the typeset example.
open Relative.Four
example : real = [97,98,228,24,24,39,71,132,256] := by rfl
example : ∀ (i : Fin 4) (x : Fin 9), example4 i x ↔
    ([23,57,156,202] : List ℕ)[i.val]!.testBit x.val = true := by
  intro i x
  rfl
example : ∀ i j : Fin 9, (base i).testBit j.val = (base j).testBit i.val := by
  decide +kernel
example : ∀ x : Fin 9, (∃ i ∈ ([2,3,5] : List (Fin 9)), (base i).testBit x.val = true) ↔
    x ≠ 8 := by decide +kernel

-- The short rank argument uses only these finite facts about the printed profiles.
namespace RankCheck
def masks := real ++ [23,57,156,202]
def rows (n : ℕ) := (Finset.range 9).filter (fun x => n.testBit x = true)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
example : ∀ i : Fin 13, masks[i.val]!.testBit 8 = true ↔ i.val = 8 := by decide +kernel
example : rows masks[8]! = {8} := by decide +kernel
example : ∀ n ∈ masks, (rows n).card ≤ 4 := by decide +kernel
example : ∀ a ∈ masks, ∀ b ∈ masks, a + b ≠ 255 := by decide +kernel
example : ∀ a ∈ masks, ∀ b ∈ masks,
    ¬ Finset.range 8 ⊆ rows a ∪ rows b := by decide +kernel
example : rows (base 2) ∪ rows (base 3) ∪ rows (base 5) ∪ rows (base 8) =
    Finset.range 9 := by decide +kernel
end RankCheck

#check Relative.Four.works
#check Relative.Four.fourLimit
#check Relative.sharpFour
