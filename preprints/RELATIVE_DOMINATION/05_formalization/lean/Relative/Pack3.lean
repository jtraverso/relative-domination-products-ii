import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg112 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 78, 521, 556, 853][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨2,12,19,48,1919⟩,
    ⟨2,12,3,48,895⟩]

theorem bound112 : (Input.system (aux[12]?.getD [])).Bound 5 := by
  apply proveBound cfg112
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg113 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 106, 553, 556, 849][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩]

theorem bound113 : (Input.system (aux[13]?.getD [])).Bound 5 := by
  apply proveBound cfg113
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg114 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 142, 549, 553, 556][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨1,10,21,104,1535⟩,
    ⟨1,2,21,8,1439⟩,
    ⟨2,12,19,48,1663⟩,
    ⟨2,12,3,48,639⟩]

theorem bound114 : (Input.system (aux[14]?.getD [])).Bound 5 := by
  apply proveBound cfg114
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg115 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 142, 172, 680, 788][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,6,25,390,1727⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1727⟩,
    ⟨2,6,25,100,1791⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,25,4,1727⟩,
    ⟨2,4,11,4,895⟩]

theorem bound115 : (Input.system (aux[15]?.getD [])).Bound 5 := by
  apply proveBound cfg115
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
