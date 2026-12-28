import Relative.Reflect
namespace Relative.Chip
def cfg15 : Config 11 where
  ext i := [640, 1280, 1040, 576, 193, 316, 295, 453, 837, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 3, 3, 4, 2][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,9,22,385,2031⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,22,1,1647⟩,
    ⟨0,1,14,1,1519⟩,
    ⟨1,6,25,6,959⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,25,2,959⟩,
    ⟨2,6,25,100,1023⟩,
    ⟨2,12,19,388,1023⟩,
    ⟨2,4,27,4,1023⟩,
    ⟨2,4,25,4,959⟩,
    ⟨2,4,19,4,895⟩,
    ⟨2,4,11,4,511⟩]

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard15 : Guard cfg15 := by unfold Guard; decide +kernel
theorem pair15 : Compatible cfg15 := by unfold Compatible; decide +kernel
theorem shape15 : violation cfg15 = 0 := by decide +kernel
theorem paid15 : over cfg15 = 0 := by decide +kernel

theorem pass15 : (table cfg15).Pass := certified cfg15 shape15 pair15 guard15 paid15
theorem support15 : Supports cfg15 (Input.chosen 5) := by unfold Supports; decide +kernel
theorem bound15 : (Input.system (Input.chosen 5)).Bound 5 :=
  proveBound cfg15 _ support15 pass15
end Relative.Chip
