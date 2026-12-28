import Relative.Reflect
namespace Relative.Chip
def cfg9 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 236, 469, 470][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,22,1,1519⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,19,4,1279⟩,
    ⟨2,4,11,4,895⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard9 : Guard cfg9 := by unfold Guard; decide +kernel
theorem pair9 : Compatible cfg9 := by unfold Compatible; decide +kernel
theorem shape9 : violation cfg9 = 0 := by decide +kernel
theorem paid9 : over cfg9 = 0 := by decide +kernel

theorem pass9 : (table cfg9).Pass := certified cfg9 shape9 pair9 guard9 paid9
theorem support9 : Supports cfg9 (Input.entries[9]?.getD []) := by unfold Supports; decide +kernel
theorem bound9 : (Input.system (Input.entries[9]?.getD [])).Bound 5 :=
  proveBound cfg9 _ support9 pass9
end Relative.Chip
