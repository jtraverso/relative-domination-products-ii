import Nine
import Relative.EightSound
import Relative.Octagon

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section

/-- The six possible matrices are a necessary condition, not a list of violations. -/
def EightLeft (F : Frame X9) :=
  ∀ x, isolated F = {x} → Rank F.2 3 (fun z => z ∈ T F x) → Eight.Listed F x

theorem outsideList {F : Frame X9} (h : Saturated F) (n : Sparse F)
    (l : LongTail F) (b : ¬ EightLeft F) : (sys F h.1).Bound 4 := by
  unfold EightLeft at b
  push Not at b
  obtain ⟨x,a,r,f⟩ := b
  have z := (l x (by simp [a]) r).1
  have s := splitSize F x
  rw [z,card_empty] at s
  change _ = 9 at s
  exact Eight.discharge h n a z r (by omega) f Eight.allCases Eight.checked

theorem sixLeft : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → Cases F → LongTail F →
      EightLeft F → (sys F h.1).Bound 4 := by
  rw [frontier]
  constructor
  · exact fun f F h a b l _ => f F h a b l
  intro f F h a b l
  by_cases d : EightLeft F
  · exact f F h a b l d
  exact outsideList h a.1 l d
end
end Relative.Saturation
