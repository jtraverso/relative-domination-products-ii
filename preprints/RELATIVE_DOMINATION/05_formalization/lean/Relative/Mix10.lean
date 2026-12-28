import Relative.Reflect
namespace Relative.Chip
def cfg10 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 311, 469, 470][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,11,4,895⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard10 : Guard cfg10 := by unfold Guard; decide +kernel
theorem pair10 : Compatible cfg10 := by unfold Compatible; decide +kernel
theorem shape10 : violation cfg10 = 0 := by decide +kernel
theorem paid10 : over cfg10 = 0 := by decide +kernel

theorem pass10 : (table cfg10).Pass := certified cfg10 shape10 pair10 guard10 paid10
theorem support10 : Supports cfg10 (Input.entries[10]?.getD []) := by unfold Supports; decide +kernel
theorem bound10 : (Input.system (Input.entries[10]?.getD [])).Bound 5 :=
  proveBound cfg10 _ support10 pass10
end Relative.Chip
