import Relative.Reflect
namespace Relative.Chip
def cfg2 : Config 11 where
  ext i := [640, 1280, 1040, 576, 193, 316, 237, 453, 581, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,25,480,1639⟩,
    ⟨1,6,9,480,615⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1511⟩,
    ⟨1,2,25,32,1639⟩,
    ⟨1,2,5,32,487⟩,
    ⟨1,2,9,32,615⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard2 : Guard cfg2 := by unfold Guard; decide +kernel
theorem pair2 : Compatible cfg2 := by unfold Compatible; decide +kernel
theorem shape2 : violation cfg2 = 0 := by decide +kernel
theorem paid2 : over cfg2 = 0 := by decide +kernel

theorem pass2 : (table cfg2).Pass := certified cfg2 shape2 pair2 guard2 paid2
theorem support2 : Supports cfg2 (Input.entries[2]?.getD []) := by unfold Supports; decide +kernel
theorem bound2 : (Input.system (Input.entries[2]?.getD [])).Bound 5 :=
  proveBound cfg2 _ support2 pass2
end Relative.Chip
