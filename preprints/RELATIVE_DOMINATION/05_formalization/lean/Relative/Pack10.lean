import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg140 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 313, 469, 853][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,5,26,65,1663⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨2,5,10,65,895⟩,
    ⟨1,6,25,480,1911⟩,
    ⟨1,6,9,480,887⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2039⟩,
    ⟨1,2,13,32,1015⟩,
    ⟨1,2,21,32,1527⟩,
    ⟨1,2,25,32,1911⟩,
    ⟨1,2,5,32,503⟩,
    ⟨1,2,9,32,887⟩]

theorem bound140 : (Input.system (aux[40]?.getD [])).Bound 5 := by
  apply proveBound cfg140
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg141 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 315, 465, 466][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,26,65,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨2,5,10,65,511⟩,
    ⟨1,2,28,32,2018⟩]

theorem bound141 : (Input.system (aux[41]?.getD [])).Bound 5 := by
  apply proveBound cfg141
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg142 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 315, 553, 680, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩]

theorem bound142 : (Input.system (aux[42]?.getD [])).Bound 5 := by
  apply proveBound cfg142
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg143 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 315, 338, 553, 849][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩]

theorem bound143 : (Input.system (aux[43]?.getD [])).Bound 5 := by
  apply proveBound cfg143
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
