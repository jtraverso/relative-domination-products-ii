import Relative.Basic
namespace Relative
open Finset
def safe {m : ℕ} (P : Fin m → ℕ) (order : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, mask => order.any fun x => !(mask.testBit x) &&
      (List.finRange m).all fun i =>
        !(P i |>.testBit x) || safe P order k (mask ||| P i)

theorem safeSound {m : ℕ} (P : Fin m → ℕ) (order : List ℕ) (k mask : ℕ)
    (s : Finset (Fin m)) (ok : safe P order k mask = true)
    (cover : ∀ x ∈ order, mask.testBit x = true ∨ ∃ i ∈ s, (P i).testBit x = true) :
    k ≤ s.card := by
  induction k generalizing mask s with
  | zero => omega
  | succ k ih =>
    rw [safe,List.any_eq_true] at ok
    obtain ⟨x,hx,e⟩ := ok
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at e
    obtain ⟨i,hi,hit⟩ := (cover x hx).resolve_left (by simp [e.1])
    have b := e.2 i (by simp)
    simp only [hit,Bool.not_true,Bool.false_or] at b
    have rest : ∀ y ∈ order, (mask ||| P i).testBit y = true ∨
        ∃ j ∈ s.erase i, (P j).testBit y = true := by
      intro y hy
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases cover y hy with g|⟨j,hj,jy⟩
      · exact .inl (.inl g)
      · by_cases eq : j = i
        · exact .inl (.inr (eq ▸ jy))
        · exact .inr ⟨j,mem_erase.mpr ⟨eq,hj⟩,jy⟩
    have step := ih _ _ b rest
    have eq := card_erase_add_one hi
    omega

def base : Fin 17 → ℕ := fun i =>
  [15,39,7,25,24,98,96,384,384,512,1024,640,1280,1040,576,193,316][i.val]!
def core : Fin 15 → ℕ := fun i =>
  [97,98,228,24,24,39,71,132,256,260,264,272,288,320,384][i.val]!

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
theorem baseOK : safe base [4,9,10,7,8,2,6,5,1,0,3] 5 0 = true := by decide +kernel
theorem coreOK : safe core [3,4,8,0,1,7,2,5,6] 4 0 = true := by decide +kernel
end Relative
