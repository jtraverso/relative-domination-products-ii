import Relative.Reflect
namespace Relative.Chip
def cfg5 : Config 11 where
  ext i := [640, 1280, 1040, 576, 193, 316, 109, 453, 837, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,25,480,1895⟩,
    ⟨1,6,9,480,871⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1511⟩,
    ⟨1,2,25,32,1895⟩,
    ⟨1,2,5,32,487⟩,
    ⟨1,2,9,32,871⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard5 : Guard cfg5 := by unfold Guard; decide +kernel
theorem pair5 : Compatible cfg5 := by unfold Compatible; decide +kernel
theorem shape5 : violation cfg5 = 0 := by decide +kernel
theorem paid5 : over cfg5 = 0 := by decide +kernel

theorem pass5 : (table cfg5).Pass := certified cfg5 shape5 pair5 guard5 paid5
theorem support5 : Supports cfg5 (Input.entries[5]?.getD []) := by unfold Supports; decide +kernel
theorem bound5 : (Input.system (Input.entries[5]?.getD [])).Bound 5 :=
  proveBound cfg5 _ support5 pass5
end Relative.Chip
