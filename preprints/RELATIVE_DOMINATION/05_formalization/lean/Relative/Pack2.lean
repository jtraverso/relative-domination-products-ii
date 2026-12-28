import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg108 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 46, 680, 1044, 1068][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,26,1,1647⟩,
    ⟨1,6,25,390,1727⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1727⟩,
    ⟨2,5,26,28,1663⟩,
    ⟨2,6,25,100,1791⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,25,4,1727⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,26,4,1647⟩]

theorem bound108 : (Input.system (aux[8]?.getD [])).Bound 5 := by
  apply proveBound cfg108
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg109 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 46, 57, 1044, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩]

theorem bound109 : (Input.system (aux[9]?.getD [])).Bound 5 := by
  apply proveBound cfg109
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg110 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 53, 54, 57, 1068][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,26,1,1647⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,5,26,28,1663⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,11,4,639⟩,
    ⟨2,4,26,4,1647⟩]

theorem bound110 : (Input.system (aux[10]?.getD [])).Bound 5 := by
  apply proveBound cfg110
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg111 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 58, 206, 1044, 1068][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,26,1,1647⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,5,26,28,1663⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,11,4,639⟩,
    ⟨2,4,26,4,1647⟩]

theorem bound111 : (Input.system (aux[11]?.getD [])).Bound 5 := by
  apply proveBound cfg111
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
