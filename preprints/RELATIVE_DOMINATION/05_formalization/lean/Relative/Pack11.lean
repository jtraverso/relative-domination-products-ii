import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg144 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 342, 521, 524, 549][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 2, 3, 3, 2, 2, 1, 4][x.val]!)
  guard := 2023
  data := [
    ⟨1,3,28,10,1535⟩,
    ⟨2,5,26,18,1663⟩,
    ⟨2,5,10,18,639⟩,
    ⟨2,12,19,48,1663⟩,
    ⟨2,12,3,48,639⟩,
    ⟨2,4,27,16,1919⟩,
    ⟨2,4,11,16,895⟩]

theorem bound144 : (Input.system (aux[44]?.getD [])).Bound 5 := by
  apply proveBound cfg144
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg145 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 342, 405, 549, 853][i.val]!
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

theorem bound145 : (Input.system (aux[45]?.getD [])).Bound 5 := by
  apply proveBound cfg145
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg146 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 401, 402, 553, 680][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,26,65,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨2,5,10,65,511⟩,
    ⟨1,2,28,32,2018⟩]

theorem bound146 : (Input.system (aux[46]?.getD [])).Bound 5 := by
  apply proveBound cfg146
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg147 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 404, 549, 556, 680][i.val]!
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
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,25,4,1599⟩,
    ⟨2,4,11,4,895⟩]

theorem bound147 : (Input.system (aux[47]?.getD [])).Bound 5 := by
  apply proveBound cfg147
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
