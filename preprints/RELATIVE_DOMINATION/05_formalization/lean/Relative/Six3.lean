import Relative.Reflect
namespace Relative.Chip
def cfg3 : Config 12 where
  ext i := [640, 1280, 1040, 576, 193, 316, 237, 549, 553, 581, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,25,96,1519⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,25,32,1519⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,5,32,615⟩]

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard3 : Guard cfg3 := by unfold Guard; decide +kernel
theorem pair3 : Compatible cfg3 := by unfold Compatible; decide +kernel
theorem shape3 : violation cfg3 = 0 := by decide +kernel
theorem paid3 : over cfg3 = 0 := by decide +kernel

theorem pass3 : (table cfg3).Pass := certified cfg3 shape3 pair3 guard3 paid3
theorem support3 : Supports cfg3 (Input.chosen 1) := by unfold Supports; decide +kernel
theorem bound3 : (Input.system (Input.chosen 1)).Bound 5 :=
  proveBound cfg3 _ support3 pass3
end Relative.Chip
