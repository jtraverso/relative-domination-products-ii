import Relative.Reflect
namespace Relative.Chip
def cfg12 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 311, 453, 837, 1312][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 3, 3, 4, 2][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,9,22,385,2031⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,22,1,1903⟩,
    ⟨0,1,14,1,1519⟩,
    ⟨1,6,25,6,959⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,25,2,959⟩,
    ⟨2,6,25,100,1023⟩,
    ⟨2,12,19,388,1023⟩,
    ⟨2,4,27,4,1023⟩,
    ⟨2,4,25,4,959⟩,
    ⟨2,4,19,4,895⟩,
    ⟨2,4,11,4,511⟩]

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard12 : Guard cfg12 := by unfold Guard; decide +kernel
theorem pair12 : Compatible cfg12 := by unfold Compatible; decide +kernel
theorem shape12 : violation cfg12 = 0 := by decide +kernel
theorem paid12 : over cfg12 = 0 := by decide +kernel

theorem pass12 : (table cfg12).Pass := certified cfg12 shape12 pair12 guard12 paid12
theorem support12 : Supports cfg12 (Input.chosen 4) := by unfold Supports; decide +kernel
theorem bound12 : (Input.system (Input.chosen 4)).Bound 5 :=
  proveBound cfg12 _ support12 pass12
end Relative.Chip
