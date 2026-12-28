import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag7 : List ℕ := [43, 46, 78, 106, 142, 237, 556]
def rule7 : Config 12 where
  ext i := [43, 46, 78, 106, 142, 237, 316, 556, 576, 640, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2023
  data := [⟨2,5,10,18,639⟩,
    ⟨1,2,21,8,1439⟩,
    ⟨1,2,28,8,1945⟩,
    ⟨1,3,28,15,1951⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨1,2,29,8,1951⟩]

theorem pay7 : (system bag7).Bound 5 := by
  apply proveBound rule7
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag16 : List ℕ := [311, 342, 405, 549, 853, 1044]
def rule16 : Config 10 where
  ext i := [193, 311, 316, 342, 405, 549, 640, 853, 1044, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1919⟩]

theorem pay16 : (system bag16).Bound 5 := by
  apply proveBound rule16
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag31 : List ℕ := [233, 315, 465, 466]
def rule31 : Config 9 where
  ext i := [233, 315, 316, 465, 466, 576, 640, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩]

theorem pay31 : (system bag31).Bound 5 := by
  apply proveBound rule31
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
