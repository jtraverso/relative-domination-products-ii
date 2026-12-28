import Relative.PairBound
namespace Relative.Compact
open Input Chip
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def bag0 : List ℕ := [206, 234, 236, 286, 310, 314, 465, 470]
def rule0 : Config 13 where
  ext i := [206, 234, 236, 286, 310, 314, 316, 465, 470, 576, 640, 1040, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2023
  data := [⟨1,2,5,8,479⟩,
    ⟨2,5,10,18,639⟩,
    ⟨1,2,21,8,1503⟩,
    ⟨1,2,13,8,927⟩,
    ⟨1,2,28,8,1945⟩,
    ⟨1,3,28,15,1951⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨1,2,29,8,1951⟩]

theorem pay0 : (system bag0).Bound 5 := by
  apply proveBound rule0
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag23 : List ℕ := [237, 309, 313, 469, 581]
def rule23 : Config 9 where
  ext i := [237, 309, 313, 316, 469, 581, 640, 1040, 1280][i.val]!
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

theorem pay23 : (system bag23).Bound 5 := by
  apply proveBound rule23
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def bag24 : List ℕ := [226, 229, 311, 405, 672, 1044]
def rule24 : Config 9 where
  ext i := [226, 229, 311, 316, 405, 576, 672, 1044, 1280][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [⟨0,1,22,1,1519⟩,
    ⟨0,1,28,1,1967⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨2,4,11,4,895⟩,
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨2,4,27,4,1919⟩]

theorem pay24 : (system bag24).Bound 5 := by
  apply proveBound rule24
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
