import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg132 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 270, 299, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2031⟩,
    ⟨2,4,27,64,1535⟩]

theorem bound132 : (Input.system (aux[32]?.getD [])).Bound 5 := by
  apply proveBound cfg132
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg133 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 279, 283, 521, 524][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,1015⟩]

theorem bound133 : (Input.system (aux[33]?.getD [])).Bound 5 := by
  apply proveBound cfg133
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg134 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 283, 286, 469, 470][i.val]!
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

theorem bound134 : (Input.system (aux[34]?.getD [])).Bound 5 := by
  apply proveBound cfg134
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg135 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 283, 286, 521, 853][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨2,12,19,48,1919⟩,
    ⟨2,12,3,48,895⟩]

theorem bound135 : (Input.system (aux[35]?.getD [])).Bound 5 := by
  apply proveBound cfg135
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
