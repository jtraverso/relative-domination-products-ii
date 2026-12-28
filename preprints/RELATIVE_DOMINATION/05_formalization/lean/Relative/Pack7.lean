import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg128 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 233, 234, 315, 466][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,26,65,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨2,5,10,65,511⟩,
    ⟨1,2,28,32,2018⟩]

theorem bound128 : (Input.system (aux[28]?.getD [])).Bound 5 := by
  apply proveBound cfg128
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg129 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 234, 236, 286, 310][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,22,1,1519⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,19,4,1279⟩,
    ⟨2,4,11,4,895⟩]

theorem bound129 : (Input.system (aux[29]?.getD [])).Bound 5 := by
  apply proveBound cfg129
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg130 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 234, 237, 680, 1044][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,22,1,1519⟩,
    ⟨1,6,25,390,1727⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1727⟩,
    ⟨2,6,25,100,1791⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,19,4,1279⟩,
    ⟨2,4,25,4,1727⟩,
    ⟨2,4,11,4,895⟩]

theorem bound130 : (Input.system (aux[30]?.getD [])).Bound 5 := by
  apply proveBound cfg130
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg131 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 237, 309, 313, 553][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,25,96,1519⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,1015⟩,
    ⟨1,2,25,32,1519⟩]

theorem bound131 : (Input.system (aux[31]?.getD [])).Bound 5 := by
  apply proveBound cfg131
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel
end Relative.Chip
