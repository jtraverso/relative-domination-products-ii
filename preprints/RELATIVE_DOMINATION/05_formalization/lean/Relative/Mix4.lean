import Relative.Reflect
namespace Relative.Chip
def cfg4 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 109, 469, 853][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,19,4,1151⟩,
    ⟨2,4,11,4,895⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard4 : Guard cfg4 := by unfold Guard; decide +kernel
theorem pair4 : Compatible cfg4 := by unfold Compatible; decide +kernel
theorem shape4 : violation cfg4 = 0 := by decide +kernel
theorem paid4 : over cfg4 = 0 := by decide +kernel

theorem pass4 : (table cfg4).Pass := certified cfg4 shape4 pair4 guard4 paid4
theorem support4 : Supports cfg4 (Input.entries[4]?.getD []) := by unfold Supports; decide +kernel
theorem bound4 : (Input.system (Input.entries[4]?.getD [])).Bound 5 :=
  proveBound cfg4 _ support4 pass4
end Relative.Chip
