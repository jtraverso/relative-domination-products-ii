import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag10 : List ℕ := [206, 226, 229, 236, 469, 470, 1044]
def rule10 : Config 11 where
  ext i := [206, 226, 229, 236, 316, 469, 470, 576, 640, 1044, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,22,1,1519⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,19,4,1279⟩,
    ⟨2,4,11,4,895⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1663⟩]

theorem pay10 : (system bag10).Bound 5 := by
  apply proveBound rule10
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag13 : List ℕ := [46, 205, 206, 279, 283, 470, 580]
def rule13 : Config 11 where
  ext i := [46, 205, 206, 279, 283, 316, 470, 580, 640, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,28,1,1935⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1663⟩]

theorem pay13 : (system bag13).Bound 5 := by
  apply proveBound rule13
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag34 : List ℕ := [311, 469, 470, 852, 1044]
def rule34 : Config 8 where
  ext i := [311, 316, 469, 470, 640, 852, 1044, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 1, 0, 1, 2, 2, 1, 1, 3, 4][x.val]!)
  guard := 2025
  data := [⟨1,2,12,2,887⟩,
    ⟨1,3,12,11,895⟩,
    ⟨1,2,13,22,895⟩,
    ⟨1,2,28,2,1911⟩,
    ⟨1,3,28,11,1919⟩,
    ⟨1,2,29,22,1919⟩]

theorem pay34 : (system bag34).Bound 5 := by
  apply proveBound rule34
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
