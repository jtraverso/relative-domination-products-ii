import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg120 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 205, 206, 279, 470][i.val]!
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

theorem bound120 : (Input.system (aux[20]?.getD [])).Bound 5 := by
  apply proveBound cfg120
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg121 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 206, 283, 286, 310][i.val]!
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

theorem bound121 : (Input.system (aux[21]?.getD [])).Bound 5 := by
  apply proveBound cfg121
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg122 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 206, 236, 314, 470][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,15,1951⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨1,2,28,8,1945⟩,
    ⟨1,2,29,8,2015⟩,
    ⟨1,2,13,8,991⟩,
    ⟨1,2,21,8,1503⟩,
    ⟨1,2,5,8,479⟩]

theorem bound122 : (Input.system (aux[22]?.getD [])).Bound 5 := by
  apply proveBound cfg122
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg123 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 206, 283, 469, 580][i.val]!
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

theorem bound123 : (Input.system (aux[23]?.getD [])).Bound 5 := by
  apply proveBound cfg123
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
