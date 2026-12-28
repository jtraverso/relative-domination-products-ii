import Relative.Reflect
namespace Relative.Chip
def cfg8 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 234, 236, 470][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,15,1951⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨1,2,28,8,1945⟩,
    ⟨1,2,29,8,2015⟩,
    ⟨1,2,13,8,991⟩,
    ⟨1,2,21,8,1503⟩,
    ⟨1,2,5,8,479⟩]

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard8 : Guard cfg8 := by unfold Guard; decide +kernel
theorem pair8 : Compatible cfg8 := by unfold Compatible; decide +kernel
theorem shape8 : violation cfg8 = 0 := by decide +kernel
theorem paid8 : over cfg8 = 0 := by decide +kernel

theorem pass8 : (table cfg8).Pass := certified cfg8 shape8 pair8 guard8 paid8
theorem support8 : Supports cfg8 (Input.chosen 3) := by unfold Supports; decide +kernel
theorem bound8 : (Input.system (Input.chosen 3)).Bound 5 :=
  proveBound cfg8 _ support8 pass8
end Relative.Chip
