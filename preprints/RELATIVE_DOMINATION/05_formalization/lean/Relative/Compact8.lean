import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag8 : List ℕ := [109, 309, 313, 549, 553, 556, 853]
def rule8 : Config 12 where
  ext i := [109, 193, 309, 313, 316, 549, 553, 556, 640, 853, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [⟨2,5,10,18,895⟩,
    ⟨2,12,3,48,639⟩,
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1919⟩,
    ⟨2,12,19,48,1663⟩]

theorem pay8 : (system bag8).Bound 5 := by
  apply proveBound rule8
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag15 : List ℕ := [109, 549, 553, 837, 1068, 1320]
def rule15 : Config 10 where
  ext i := [109, 193, 316, 549, 553, 640, 837, 1040, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [⟨1,2,5,32,615⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,2,29,32,2023⟩]

theorem pay15 : (system bag15).Bound 5 := by
  apply proveBound rule15
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag32 : List ℕ := [233, 234, 315, 450, 1320]
def rule32 : Config 9 where
  ext i := [233, 234, 315, 316, 450, 576, 640, 1040, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,5,26,65,1663⟩]

theorem pay32 : (system bag32).Bound 5 := by
  apply proveBound rule32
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
