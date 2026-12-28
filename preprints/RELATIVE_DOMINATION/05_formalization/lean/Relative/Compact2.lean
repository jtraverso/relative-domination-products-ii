import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag2 : List ℕ := [78, 279, 283, 286, 342, 521, 524, 853]
def rule2 : Config 13 where
  ext i := [78, 193, 279, 283, 286, 316, 342, 521, 524, 640, 853, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [⟨2,5,10,18,895⟩,
    ⟨2,12,3,48,895⟩,
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1919⟩,
    ⟨2,12,19,48,1919⟩]

theorem pay2 : (system bag2).Bound 5 := by
  apply proveBound rule2
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag21 : List ℕ := [46, 286, 311, 315]
def rule21 : Config 10 where
  ext i := [46, 193, 286, 311, 315, 316, 576, 640, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [⟨2,5,18,65,1151⟩,
    ⟨1,2,13,32,1015⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨1,2,29,32,2039⟩]

theorem pay21 : (system bag21).Bound 5 := by
  apply proveBound rule21
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag26 : List ℕ := [106, 315, 338, 553, 849]
def rule26 : Config 10 where
  ext i := [106, 193, 315, 316, 338, 553, 640, 849, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [⟨2,5,10,18,895⟩,
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1919⟩]

theorem pay26 : (system bag26).Bound 5 := by
  apply proveBound rule26
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel
end Relative.Compact
