import Relative.Reflect
namespace Relative.Chip
def cfg13 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 311, 549, 853][i.val]!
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
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,11,4,895⟩]


set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem guard13 : Guard cfg13 := by unfold Guard; decide +kernel
theorem pair13 : Compatible cfg13 := by unfold Compatible; decide +kernel
theorem shape13 : violation cfg13 = 0 := by decide +kernel
theorem paid13 : over cfg13 = 0 := by decide +kernel

theorem pass13 : (table cfg13).Pass := certified cfg13 shape13 pair13 guard13 paid13
theorem support13 : Supports cfg13 (Input.entries[13]?.getD []) := by unfold Supports; decide +kernel
theorem bound13 : (Input.system (Input.entries[13]?.getD [])).Bound 5 :=
  proveBound cfg13 _ support13 pass13
end Relative.Chip
