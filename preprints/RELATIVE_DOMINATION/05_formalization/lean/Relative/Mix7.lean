import Relative.Reflect
namespace Relative.Chip
def cfg7 : Config 12 where
  ext i := [640, 1280, 1040, 576, 193, 316, 109, 549, 553, 837, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,5,32,615⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard7 : Guard cfg7 := by unfold Guard; decide +kernel
theorem pair7 : Compatible cfg7 := by unfold Compatible; decide +kernel
theorem shape7 : violation cfg7 = 0 := by decide +kernel
theorem paid7 : over cfg7 = 0 := by decide +kernel

theorem pass7 : (table cfg7).Pass := certified cfg7 shape7 pair7 guard7 paid7
theorem support7 : Supports cfg7 (Input.entries[7]?.getD []) := by unfold Supports; decide +kernel
theorem bound7 : (Input.system (Input.entries[7]?.getD [])).Bound 5 :=
  proveBound cfg7 _ support7 pass7
end Relative.Chip
