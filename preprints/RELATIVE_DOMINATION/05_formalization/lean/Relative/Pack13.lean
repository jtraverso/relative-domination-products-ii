import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg152 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 469, 470, 852, 1044][i.val]!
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

theorem bound152 : (Input.system (aux[52]?.getD [])).Bound 5 := by
  apply proveBound cfg152
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg153 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 529, 549, 1044, 1064][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 3, 3, 4, 2][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,9,22,385,2031⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨0,1,22,1,1647⟩,
    ⟨1,6,25,6,959⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,10,21,386,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,25,2,959⟩,
    ⟨1,2,21,2,1599⟩,
    ⟨2,6,25,100,1023⟩,
    ⟨2,12,19,388,1023⟩,
    ⟨2,4,27,4,1023⟩,
    ⟨2,4,25,4,959⟩,
    ⟨2,4,19,4,895⟩,
    ⟨2,4,11,4,511⟩]

theorem bound153 : (Input.system (aux[53]?.getD [])).Bound 5 := by
  apply proveBound cfg153
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg154 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 533, 556, 1044, 1060][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,5,26,389,1647⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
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
    ⟨2,4,25,4,1599⟩,
    ⟨2,4,11,4,895⟩,
    ⟨2,4,26,4,1639⟩]

theorem bound154 : (Input.system (aux[54]?.getD [])).Bound 5 := by
  apply proveBound cfg154
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg155 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 556, 1068, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2031⟩]

theorem bound155 : (Input.system (aux[55]?.getD [])).Bound 5 := by
  apply proveBound cfg155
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
