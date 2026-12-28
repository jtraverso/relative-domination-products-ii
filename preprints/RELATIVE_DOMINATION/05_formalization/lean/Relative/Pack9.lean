import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg136 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 286, 524, 648, 1036][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨1,6,25,390,1599⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1599⟩,
    ⟨2,6,25,100,1663⟩,
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,25,4,1567⟩,
    ⟨2,4,11,4,895⟩]

theorem bound136 : (Input.system (aux[36]?.getD [])).Bound 5 := by
  apply proveBound cfg136
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg137 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 286, 1044, 1288][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,11,4,895⟩]

theorem bound137 : (Input.system (aux[37]?.getD [])).Bound 5 := by
  apply proveBound cfg137
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg138 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 309, 313, 549, 556][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,1015⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,5,32,615⟩]

theorem bound138 : (Input.system (aux[38]?.getD [])).Bound 5 := by
  apply proveBound cfg138
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg139 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 311, 672, 1044, 1060][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,26,1,1647⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,5,26,28,1663⟩,
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,26,4,1639⟩]

theorem bound139 : (Input.system (aux[39]?.getD [])).Bound 5 := by
  apply proveBound cfg139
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
