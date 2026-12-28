import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag1 : List ℕ := [162, 165, 406, 524, 549, 672, 789, 1044]
def rule1 : Config 12 where
  ext i := [162, 165, 193, 316, 406, 524, 549, 576, 672, 789, 1044, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1967⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1599⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,25,4,1567⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,6,25,390,1599⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,6,25,100,1663⟩,
    ⟨2,4,27,4,1919⟩]

theorem pay1 : (system bag1).Bound 5 := by
  apply proveBound rule1
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag22 : List ℕ := [270, 295, 453, 837, 1044, 1068, 1320]
def rule22 : Config 9 where
  ext i := [270, 295, 316, 453, 640, 837, 1044, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [⟨1,2,5,32,487⟩,
    ⟨1,2,9,32,871⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,9,480,871⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1511⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,2,25,32,1895⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨1,6,25,480,1895⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨2,4,27,64,1919⟩]

theorem pay22 : (system bag22).Bound 5 := by
  apply proveBound rule22
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag25 : List ℕ := [295, 549, 837, 1068, 1320]
def rule25 : Config 9 where
  ext i := [193, 295, 316, 549, 640, 837, 1040, 1068, 1320][i.val]!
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

theorem pay25 : (system bag25).Bound 5 := by
  apply proveBound rule25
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
