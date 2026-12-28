import Relative.Reflect
namespace Relative.Chip
def cfg0 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 234, 237, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2031⟩,
    ⟨1,2,21,32,1519⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard0 : Guard cfg0 := by unfold Guard; decide +kernel
theorem pair0 : Compatible cfg0 := by unfold Compatible; decide +kernel
theorem shape0 : violation cfg0 = 0 := by decide +kernel
theorem paid0 : over cfg0 = 0 := by decide +kernel

theorem pass0 : (table cfg0).Pass := certified cfg0 shape0 pair0 guard0 paid0
theorem support0 : Supports cfg0 (Input.entries[0]?.getD []) := by unfold Supports; decide +kernel
theorem bound0 : (Input.system (Input.entries[0]?.getD [])).Bound 5 :=
  proveBound cfg0 _ support0 pass0
end Relative.Chip
