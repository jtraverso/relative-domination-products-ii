import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag11 : List ℕ := [27, 106, 205, 286, 454, 580, 1036, 1044, 1288]
def rule11 : Config 11 where
  ext i := [27, 106, 205, 286, 316, 454, 580, 640, 1036, 1044, 1288][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1967⟩,
    ⟨2,4,19,4,1151⟩,
    ⟨2,4,11,4,895⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1663⟩]

theorem pay11 : (system bag11).Bound 5 := by
  apply proveBound rule11
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag12 : List ℕ := [30, 54, 213, 214, 532, 1044, 1068]
def rule12 : Config 11 where
  ext i := [30, 54, 213, 214, 316, 532, 576, 640, 1044, 1068, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 0, 1, 2, 2, 3, 3, 1, 4][x.val]!)
  guard := 2021
  data := [⟨0,1,28,2,1527⟩,
    ⟨0,1,22,10,1653⟩,
    ⟨0,1,26,8,1945⟩,
    ⟨1,3,28,18,1535⟩,
    ⟨0,9,22,394,2037⟩,
    ⟨0,1,30,2,2039⟩,
    ⟨0,5,26,104,2041⟩,
    ⟨1,6,25,48,1535⟩,
    ⟨1,2,29,16,1535⟩]

theorem pay12 : (system bag12).Bound 5 := by
  apply proveBound rule12
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag35 : List ℕ := [109, 469, 853]
def rule35 : Config 7 where
  ext i := [109, 316, 469, 640, 853, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,19,4,1151⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1663⟩]

theorem pay35 : (system bag35).Bound 5 := by
  apply proveBound rule35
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
