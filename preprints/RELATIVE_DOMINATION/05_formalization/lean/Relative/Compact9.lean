import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag9 : List ℕ := [142, 172, 401, 402, 553, 680, 788]
def rule9 : Config 12 where
  ext i := [142, 172, 193, 316, 401, 402, 553, 576, 680, 788, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [⟨2,5,10,18,639⟩,
    ⟨1,2,21,8,1439⟩,
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨1,10,21,104,1535⟩]

theorem pay9 : (system bag9).Bound 5 := by
  apply proveBound rule9
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag14 : List ℕ := [237, 549, 553, 556, 581, 680, 1068, 1320]
def rule14 : Config 10 where
  ext i := [237, 316, 549, 553, 556, 581, 680, 1040, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [⟨1,2,5,32,615⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,25,32,1519⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,28,32,2026⟩,
    ⟨1,3,28,39,2031⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨1,6,25,96,1519⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,2,29,32,2031⟩]

theorem pay14 : (system bag14).Bound 5 := by
  apply proveBound rule14
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag33 : List ℕ := [311, 549, 837, 1312]
def rule33 : Config 8 where
  ext i := [193, 311, 316, 549, 640, 837, 1040, 1312][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [⟨1,2,5,32,615⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,13,32,999⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,2,29,32,2023⟩]

theorem pay33 : (system bag33).Bound 5 := by
  apply proveBound rule33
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
