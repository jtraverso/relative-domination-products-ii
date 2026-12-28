import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag4 : List ℕ := [169, 170, 404, 549, 556, 680, 785]
def rule4 : Config 12 where
  ext i := [169, 170, 193, 316, 404, 549, 556, 576, 680, 785, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [⟨2,5,10,18,639⟩,
    ⟨1,10,5,40,511⟩,
    ⟨2,12,3,48,639⟩,
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨1,10,21,40,1535⟩,
    ⟨2,12,19,48,1663⟩]

theorem pay4 : (system bag4).Bound 5 := by
  apply proveBound rule4
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag19 : List ℕ := [46, 57, 234, 237, 680, 1044, 1068, 1320]
def rule19 : Config 10 where
  ext i := [46, 57, 234, 237, 316, 576, 680, 1044, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [⟨2,5,18,65,1151⟩,
    ⟨1,2,25,32,1519⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨1,6,25,96,1519⟩,
    ⟨1,2,29,32,2031⟩]

theorem pay19 : (system bag19).Bound 5 := by
  apply proveBound rule19
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag28 : List ℕ := [311, 453, 837, 1044, 1060, 1312]
def rule28 : Config 8 where
  ext i := [311, 316, 453, 640, 837, 1044, 1060, 1312][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [⟨1,2,5,32,487⟩,
    ⟨1,2,9,32,871⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,9,480,871⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1511⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,25,32,1895⟩,
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨1,6,25,480,1895⟩,
    ⟨1,2,29,32,2023⟩]

theorem pay28 : (system bag28).Bound 5 := by
  apply proveBound rule28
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
