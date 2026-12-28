import Relative.Reflect
namespace Relative.Chip
def cfg11 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 311, 469, 853][i.val]!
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
theorem guard11 : Guard cfg11 := by unfold Guard; decide +kernel
theorem pair11 : Compatible cfg11 := by unfold Compatible; decide +kernel
theorem shape11 : violation cfg11 = 0 := by decide +kernel
theorem paid11 : over cfg11 = 0 := by decide +kernel

theorem pass11 : (table cfg11).Pass := certified cfg11 shape11 pair11 guard11 paid11
theorem support11 : Supports cfg11 (Input.entries[11]?.getD []) := by unfold Supports; decide +kernel
theorem bound11 : (Input.system (Input.entries[11]?.getD [])).Bound 5 :=
  proveBound cfg11 _ support11 pass11
end Relative.Chip
