import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag6 : List ℕ := [45, 170, 315, 529, 553, 680, 1064]
def rule6 : Config 12 where
  ext i := [45, 170, 193, 315, 316, 529, 553, 576, 680, 1040, 1064, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 0, 1, 2, 2, 3, 3, 1, 4][x.val]!)
  guard := 2021
  data := [⟨0,1,28,2,1511⟩,
    ⟨0,1,22,10,1649⟩,
    ⟨0,1,26,8,1977⟩,
    ⟨1,3,28,18,1535⟩,
    ⟨0,9,22,394,2033⟩,
    ⟨0,1,30,10,2033⟩,
    ⟨0,5,26,104,2041⟩]

theorem pay6 : (system bag6).Bound 5 := by
  apply proveBound rule6
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag17 : List ℕ := [45, 283, 286, 311, 469, 853]
def rule17 : Config 10 where
  ext i := [45, 283, 286, 311, 316, 469, 640, 853, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1919⟩]

theorem pay17 : (system bag17).Bound 5 := by
  apply proveBound rule17
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag30 : List ℕ := [109, 453, 837, 1068, 1320]
def rule30 : Config 8 where
  ext i := [109, 316, 453, 640, 837, 1040, 1068, 1320][i.val]!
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
    ⟨1,2,29,32,2023⟩]

theorem pay30 : (system bag30).Bound 5 := by
  apply proveBound rule30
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
