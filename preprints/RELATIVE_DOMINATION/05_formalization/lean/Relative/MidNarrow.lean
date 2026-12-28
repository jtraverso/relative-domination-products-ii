import Relative.MidProof170
import Relative.TwinCases
import Relative.MidProof3
import Relative.MidProof25
import Relative.MidWatch
import Relative.MidProof49
import Relative.MidProof60
import Relative.MidProof90
import Relative.MidProof118
import Relative.MidProof137
import Relative.MidProof0
import Relative.MidProof6
import Relative.MidProof9
import Relative.MidProof48
import Relative.MidProof65
import Relative.MidProof69
import Relative.MidProof89
import Relative.MidProof152
import Relative.MidApply
import Relative.MidOK
import Relative.MidShield
import Relative.MidBundle
import Relative.MidSponsor
import Relative.MidJoint
import Relative.MidReject
namespace Relative.Packets.Middle
open Saturation
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
def paid : List Idx := [4, 5, 8, 10, 12, 14, 15, 17, 19, 22, 24, 27, 29, 31, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 51, 53, 54, 57, 61, 62, 63, 72, 73, 81, 83, 85, 87, 88, 91, 95, 101, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 124, 128, 129, 130, 142, 143, 148, 149, 158, 160, 161, 162, 164, 166, 169, 171, 172, 173, 174, 175, 176, 1, 2, 13, 58, 67, 56, 141, 11, 23, 26, 28, 32, 33, 35, 41, 47, 50, 82, 84, 86, 97, 106, 112, 123, 125, 146, 147, 16, 75, 21, 68, 70, 119, 154, 0, 6, 9, 48, 65, 69, 89, 152, 3, 25, 30, 49, 60, 90, 118, 137, 7, 55, 170]
def remaining : List Idx := [80]

theorem size : remaining.Nodup ∧ remaining.length = 1 := by decide +kernel

theorem cover : ∀ i : Idx, i ∈ removed ∨ i ∈ paid ∨ i ∈ remaining := by decide +kernel

theorem narrow {X : Type} [Fintype X] {F : Frame X} {x : X} {k : Idx}
    (p : Position F x k) : k ∈ remaining ∨ (sys F p.h.1).Bound 4 := by
  rcases (cover k).resolve_left (survives p) with h|h
  swap
  · exact .inl h
  right
  have n : ∀ i, free i = true → p.key i := fun _ q => (Bool.noConfusion q)
  simp only [paid,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.realize _ n _ ok4
  · exact p.realize _ n _ ok5
  · exact p.realize _ n _ ok8
  · exact p.realize _ n _ ok10
  · exact p.realize _ n _ ok12
  · exact p.realize _ n _ ok14
  · exact p.realize _ n _ ok15
  · exact p.realize _ n _ ok17
  · exact p.realize _ n _ ok19
  · exact p.realize _ n _ ok22
  · exact p.realize _ n _ ok24
  · exact p.realize _ n _ ok27
  · exact p.realize _ n _ ok29
  · exact p.realize _ n _ ok31
  · exact p.realize _ n _ ok34
  · exact p.realize _ n _ ok36
  · exact p.realize _ n _ ok37
  · exact p.realize _ n _ ok38
  · exact p.realize _ n _ ok39
  · exact p.realize _ n _ ok40
  · exact p.realize _ n _ ok42
  · exact p.realize _ n _ ok43
  · exact p.realize _ n _ ok44
  · exact p.realize _ n _ ok45
  · exact p.realize _ n _ ok46
  · exact p.realize _ n _ ok51
  · exact p.realize _ n _ ok53
  · exact p.realize _ n _ ok54
  · exact p.realize _ n _ ok57
  · exact p.realize _ n _ ok61
  · exact p.realize _ n _ ok62
  · exact p.realize _ n _ ok63
  · exact p.realize _ n _ ok72
  · exact p.realize _ n _ ok73
  · exact p.realize _ n _ ok81
  · exact p.realize _ n _ ok83
  · exact p.realize _ n _ ok85
  · exact p.realize _ n _ ok87
  · exact p.realize _ n _ ok88
  · exact p.realize _ n _ ok91
  · exact p.realize _ n _ ok95
  · exact p.realize _ n _ ok101
  · exact p.realize _ n _ ok102
  · exact p.realize _ n _ ok104
  · exact p.realize _ n _ ok105
  · exact p.realize _ n _ ok107
  · exact p.realize _ n _ ok108
  · exact p.realize _ n _ ok109
  · exact shield110 p
  · exact p.realize _ n _ ok111
  · exact p.realize _ n _ ok113
  · exact p.realize _ n _ ok115
  · exact p.realize _ n _ ok116
  · exact p.realize _ n _ ok117
  · exact p.realize _ n _ ok124
  · exact p.realize _ n _ ok128
  · exact shield129 p
  · exact p.realize _ n _ ok130
  · exact p.realize _ n _ ok142
  · exact p.realize _ n _ ok143
  · exact p.realize _ n _ ok148
  · exact p.realize _ n _ ok149
  · exact shield158 p
  · exact p.realize _ n _ ok160
  · exact p.realize _ n _ ok161
  · exact shield162 p
  · exact p.realize _ n _ ok164
  · exact shield166 p
  · exact p.realize _ n _ ok169
  · exact p.realize _ n _ ok171
  · exact p.realize _ n _ ok172
  · exact shield173 p
  · exact p.realize _ n _ ok174
  · exact shield175 p
  · exact p.realize _ n _ ok176
  · exact shift1 p
  · exact shift2 p
  · exact shift13 p
  · exact shift58 p
  · exact shift67 p
  · exact shift56 p
  · exact shift141 p
  · exact reserve11 p
  · exact reserve23 p
  · exact reserve26 p
  · exact reserve28 p
  · exact reserve32 p
  · exact reserve33 p
  · exact reserve35 p
  · exact reserve41 p
  · exact reserve47 p
  · exact reserve50 p
  · exact reserve82 p
  · exact reserve84 p
  · exact reserve86 p
  · exact reserve97 p
  · exact reserve106 p
  · exact reserve112 p
  · exact reserve123 p
  · exact reserve125 p
  · exact reserve146 p
  · exact reserve147 p
  · exact reserve16 p
  · exact reserve75 p
  · exact joint21 p
  · exact joint68 p
  · exact joint70 p
  · exact joint119 p
  · exact joint154 p
  · exact split0 p
  · exact split6 p
  · exact split9 p
  · exact split48 p
  · exact split65 p
  · exact split69 p
  · exact split89 p
  · exact split152 p
  · exact split3 p
  · exact split25 p
  · exact watch30 p
  · exact split49 p
  · exact split60 p
  · exact split90 p
  · exact split118 p
  · exact split137 p
  · exact twin7 p
  · exact twin55 p
  · exact split170 p
end Relative.Packets.Middle
