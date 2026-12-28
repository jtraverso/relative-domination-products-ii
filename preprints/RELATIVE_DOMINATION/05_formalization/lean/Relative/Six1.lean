import Relative.Reflect
namespace Relative.Chip
def cfg1 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 237, 469, 581][i.val]!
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
theorem guard1 : Guard cfg1 := by unfold Guard; decide +kernel
theorem pair1 : Compatible cfg1 := by unfold Compatible; decide +kernel
theorem shape1 : violation cfg1 = 0 := by decide +kernel
theorem paid1 : over cfg1 = 0 := by decide +kernel

theorem pass1 : (table cfg1).Pass := certified cfg1 shape1 pair1 guard1 paid1
theorem support1 : Supports cfg1 (Input.chosen 0) := by unfold Supports; decide +kernel
theorem bound1 : (Input.system (Input.chosen 0)).Bound 5 :=
  proveBound cfg1 _ support1 pass1
end Relative.Chip
