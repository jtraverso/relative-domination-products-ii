import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag3 : List ℕ := [23, 43, 46, 142, 549, 1036]
def rule3 : Config 12 where
  ext i := [23, 43, 46, 142, 193, 316, 549, 576, 640, 1036, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 3, 3, 4, 2][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1935⟩,
    ⟨1,2,25,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,511⟩,
    ⟨2,4,19,4,895⟩,
    ⟨2,4,25,4,959⟩,
    ⟨1,3,28,27,1967⟩,
    ⟨0,3,28,97,2031⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨2,6,25,102,959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,12,19,388,1023⟩,
    ⟨2,4,27,4,1023⟩]

theorem pay3 : (system bag3).Bound 5 := by
  apply proveBound rule3
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag20 : List ℕ := [43, 206, 237, 524, 648, 1068, 1288]
def rule20 : Config 10 where
  ext i := [43, 206, 237, 316, 524, 576, 648, 1040, 1068, 1288][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1943
  data := [⟨2,5,18,65,1151⟩,
    ⟨1,2,25,40,1487⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,6,25,104,1519⟩,
    ⟨1,2,29,40,1999⟩]

theorem pay20 : (system bag20).Bound 5 := by
  apply proveBound rule20
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag27 : List ℕ := [58, 286, 406, 648, 1044]
def rule27 : Config 9 where
  ext i := [58, 193, 286, 316, 406, 576, 648, 1044, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2023
  data := [⟨1,2,5,8,415⟩,
    ⟨2,5,10,18,639⟩,
    ⟨1,2,13,8,927⟩,
    ⟨1,2,21,8,1439⟩,
    ⟨1,2,28,8,1945⟩,
    ⟨1,3,28,15,1951⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨1,2,29,8,1951⟩]

theorem pay27 : (system bag27).Bound 5 := by
  apply proveBound rule27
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
