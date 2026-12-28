import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg100 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 23, 27, 1036, 1044][i.val]!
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

theorem bound100 : (Input.system (aux[0]?.getD [])).Bound 5 := by
  apply proveBound cfg100
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg101 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 30, 43, 206, 1068][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1943
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨2,6,25,72,1535⟩,
    ⟨1,2,29,8,2015⟩,
    ⟨1,2,25,8,1503⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨2,4,27,64,1535⟩]

theorem bound101 : (Input.system (aux[1]?.getD [])).Bound 5 := by
  apply proveBound cfg101
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg102 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 43, 237, 549, 556][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,6,25,96,1519⟩,
    ⟨1,10,21,416,2023⟩,
    ⟨1,10,5,416,999⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,25,32,1519⟩,
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,5,32,615⟩]

theorem bound102 : (Input.system (aux[2]?.getD [])).Bound 5 := by
  apply proveBound cfg102
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg103 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 45, 286, 311, 315][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2023⟩,
    ⟨1,2,13,32,1015⟩,
    ⟨2,4,27,64,1535⟩,
    ⟨2,4,11,64,511⟩]

theorem bound103 : (Input.system (aux[3]?.getD [])).Bound 5 := by
  apply proveBound cfg103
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
