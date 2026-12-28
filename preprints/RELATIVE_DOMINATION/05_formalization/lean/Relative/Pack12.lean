import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg148 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 405, 406, 672, 789][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
    ⟨1,3,28,26,1983⟩,
    ⟨1,2,28,2,1959⟩,
    ⟨1,2,29,2,1983⟩,
    ⟨1,2,13,2,959⟩,
    ⟨2,4,27,4,1919⟩,
    ⟨2,4,11,4,895⟩]

theorem bound148 : (Input.system (aux[48]?.getD [])).Bound 5 := by
  apply proveBound cfg148
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg149 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 406, 524, 549, 648][i.val]!
  color x := Fin.ofNat 5 ([0, 1, 2, 0, 0, 1, 1, 2, 2, 3, 4][x.val]!)
  guard := 2040
  data := [
    ⟨0,3,28,99,1967⟩,
    ⟨0,1,28,1,1935⟩,
    ⟨0,1,30,1,2031⟩,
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

theorem bound149 : (Input.system (aux[49]?.getD [])).Bound 5 := by
  apply proveBound cfg149
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg150 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 450, 1044, 1320][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1943
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨2,5,26,65,1535⟩,
    ⟨2,6,25,72,1535⟩,
    ⟨1,2,29,8,2015⟩,
    ⟨1,2,25,8,1503⟩,
    ⟨1,2,28,32,2018⟩]

theorem bound150 : (Input.system (aux[50]?.getD [])).Bound 5 := by
  apply proveBound cfg150
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg151 : Config 9 where
  ext i := [640, 1280, 1040, 576, 193, 316, 454, 1036, 1288][i.val]!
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

theorem bound151 : (Input.system (aux[51]?.getD [])).Bound 5 := by
  apply proveBound cfg151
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
