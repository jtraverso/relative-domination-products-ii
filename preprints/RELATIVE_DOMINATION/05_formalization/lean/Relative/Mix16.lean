import Relative.Reflect
namespace Relative.Chip
def cfg16 : Config 11 where
  ext i := [640, 1280, 1040, 576, 193, 316, 295, 549, 837, 1068, 1320][i.val]!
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
theorem guard16 : Guard cfg16 := by unfold Guard; decide +kernel
theorem pair16 : Compatible cfg16 := by unfold Compatible; decide +kernel
theorem shape16 : violation cfg16 = 0 := by decide +kernel
theorem paid16 : over cfg16 = 0 := by decide +kernel

theorem pass16 : (table cfg16).Pass := certified cfg16 shape16 pair16 guard16 paid16
theorem support16 : Supports cfg16 (Input.entries[16]?.getD []) := by unfold Supports; decide +kernel
theorem bound16 : (Input.system (Input.entries[16]?.getD [])).Bound 5 :=
  proveBound cfg16 _ support16 pass16
end Relative.Chip
