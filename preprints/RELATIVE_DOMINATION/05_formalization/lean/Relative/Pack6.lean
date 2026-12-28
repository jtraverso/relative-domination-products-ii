import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg124 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 206, 524, 648, 1288][i.val]!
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

theorem bound124 : (Input.system (aux[24]?.getD [])).Bound 5 := by
  apply proveBound cfg124
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg125 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 213, 214, 532, 1068][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,26,1,1647⟩,
    ⟨1,6,25,390,1599⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨1,2,25,2,1599⟩,
    ⟨2,5,26,28,1663⟩,
    ⟨2,6,25,100,1663⟩,
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,26,4,1647⟩,
    ⟨2,4,19,4,1279⟩,
    ⟨2,4,25,4,1599⟩]

theorem bound125 : (Input.system (aux[25]?.getD [])).Bound 5 := by
  apply proveBound cfg125
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg126 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 226, 229, 311, 469][i.val]!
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
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,11,4,895⟩]

theorem bound126 : (Input.system (aux[26]?.getD [])).Bound 5 := by
  apply proveBound cfg126
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg127 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 229, 234, 465, 470][i.val]!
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

theorem bound127 : (Input.system (aux[27]?.getD [])).Bound 5 := by
  apply proveBound cfg127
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
