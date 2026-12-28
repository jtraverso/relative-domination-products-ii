import EightTargets
import Relative.LastForm

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section

theorem rankThreeTail {F : Frame X9} (h : Saturated F) (n : Sparse F)
    {x} (a : isolated F = {x}) (r : Rank F.2 3 (fun z => z ∈ T F x)) :
    (sys F h.1).Bound 4 := by
  by_cases w : (T F x).card ≤ 7
  · exact tailSeven h n (by simp [a]) r w
  have size := splitSize F x
  change _ = 9 at size
  have z : K F x = ∅ := card_eq_zero.mp (by omega)
  by_cases l : Eight.Listed F x
  · by_cases f : Eight.Last F x
    · exact Eight.finish h r f
    exact Eight.narrow h n r l f
  exact Eight.discharge h n a z r (by omega) l Eight.allCases Eight.checked

def Unpaid (F : Frame X9) :=
  isolated F = ∅ ∨
  ((isolated F).card = 2 ∧ Exact F.2 2 (fun z => z ∉ isolated F)) ∨
  ∃ x, Single F x ∧
    ((T F x = ∅ ∧ (K F x).card = 8) ∨
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 7))

theorem pending : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → Unpaid F → (sys F h.1).Bound 4 := by
  rw [remaining]
  constructor
  · intro f F h a b
    apply f F h a
    rcases b with u|u|⟨x,m,t|t⟩
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr ⟨x,m,.inl t⟩)
    exact .inr (.inr ⟨x,m,.inr (.inr t)⟩)
  intro f F h a b
  rcases b with u|u|⟨x,m,t|r|t⟩
  · exact f F h a (.inl u)
  · exact f F h a (.inr (.inl u))
  · exact f F h a (.inr (.inr ⟨x,m,.inl t⟩))
  · exact rankThreeTail h a.1 m.1 r
  exact f F h a (.inr (.inr ⟨x,m,.inr t⟩))
end
end Relative.Saturation
