import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag5 : List ℕ := [46, 53, 58, 299, 553, 1068]
def rule5 : Config 12 where
  ext i := [46, 53, 58, 193, 299, 316, 553, 576, 640, 1040, 1068, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [⟨2,5,18,65,1151⟩,
    ⟨1,2,21,32,1647⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨1,10,21,416,2031⟩,
    ⟨1,2,29,32,2023⟩]

theorem pay5 : (system bag5).Bound 5 := by
  apply proveBound rule5
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag18 : List ℕ := [533, 556, 1044, 1060]
def rule18 : Config 9 where
  ext i := [193, 316, 533, 556, 576, 640, 1044, 1060, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,26,1,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1599⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,25,4,1599⟩,
    ⟨2,4,26,4,1639⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,6,25,390,1599⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,5,26,28,1663⟩,
    ⟨2,6,25,100,1663⟩,
    ⟨2,4,27,4,1663⟩]

theorem pay18 : (system bag18).Bound 5 := by
  apply proveBound rule18
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag29 : List ℕ := [237, 453, 581, 1068, 1320]
def rule29 : Config 8 where
  ext i := [237, 316, 453, 581, 640, 1040, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [⟨1,2,5,32,487⟩,
    ⟨1,2,9,32,615⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,9,480,615⟩,
    ⟨1,2,21,32,1511⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,25,32,1639⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨1,6,25,480,1639⟩,
    ⟨1,2,29,32,2023⟩]

theorem pay29 : (system bag29).Bound 5 := by
  apply proveBound rule29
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
