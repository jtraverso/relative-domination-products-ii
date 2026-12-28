import Relative.Reflect
namespace Relative.Chip
def cfg6 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 109, 549, 553, 853][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨2,12,19,48,1663⟩,
    ⟨2,12,3,48,639⟩]

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard6 : Guard cfg6 := by unfold Guard; decide +kernel
theorem pair6 : Compatible cfg6 := by unfold Compatible; decide +kernel
theorem shape6 : violation cfg6 = 0 := by decide +kernel
theorem paid6 : over cfg6 = 0 := by decide +kernel

theorem pass6 : (table cfg6).Pass := certified cfg6 shape6 pair6 guard6 paid6
theorem support6 : Supports cfg6 (Input.chosen 2) := by unfold Supports; decide +kernel
theorem bound6 : (Input.system (Input.chosen 2)).Bound 5 :=
  proveBound cfg6 _ support6 pass6
end Relative.Chip
