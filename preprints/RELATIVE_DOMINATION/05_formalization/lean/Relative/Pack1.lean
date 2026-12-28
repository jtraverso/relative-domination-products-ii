import Relative.Reflect
import Relative.Bags
namespace Relative.Chip
open Bags
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def cfg104 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 46, 206, 234, 237][i.val]!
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

theorem bound104 : (Input.system (aux[4]?.getD [])).Bound 5 := by
  apply proveBound cfg104
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg105 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 46, 286, 311, 315][i.val]!
  color x := Fin.ofNat 5 ([0, 0, 0, 1, 1, 1, 2, 3, 3, 2, 4][x.val]!)
  guard := 1951
  data := [
    ⟨1,3,28,39,2023⟩,
    ⟨2,13,18,449,1535⟩,
    ⟨2,5,18,65,1151⟩,
    ⟨1,2,28,32,2018⟩,
    ⟨1,2,29,32,2039⟩,
    ⟨1,2,13,32,1015⟩,
    ⟨2,4,27,64,1535⟩,
    ⟨2,4,11,64,511⟩]

theorem bound105 : (Input.system (aux[5]?.getD [])).Bound 5 := by
  apply proveBound cfg105
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg106 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 46, 106, 470, 580][i.val]!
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
    ⟨2,4,27,4,1663⟩,
    ⟨2,4,19,4,1151⟩,
    ⟨2,4,11,4,895⟩]

theorem bound106 : (Input.system (aux[6]?.getD [])).Bound 5 := by
  apply proveBound cfg106
  · unfold Supports
    decide +kernel
  apply certified
  · decide +kernel
  · unfold Compatible
    decide +kernel
  · unfold Guard
    decide +kernel
  · decide +kernel

def cfg107 : Config 10 where
  ext i := [640, 1280, 1040, 576, 193, 316, 46, 549, 553, 556][i.val]!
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
    ⟨1,2,21,32,1639⟩,
    ⟨1,2,5,32,615⟩]

theorem bound107 : (Input.system (aux[7]?.getD [])).Bound 5 := by
  apply proveBound cfg107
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
