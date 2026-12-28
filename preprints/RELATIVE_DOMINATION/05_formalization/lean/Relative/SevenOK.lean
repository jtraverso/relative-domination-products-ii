import Relative.SevenSound
namespace Relative.Packets.Short
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option Elab.async false

def good (k : Idx) := Test (matrix k) (first k.val) ∧ Test (matrix k) (second k.val) ∧
    (∀ i, first k.val i = 3 → second k.val i ≠ 3)
instance (k : Idx) : Decidable (good k) := by unfold good;infer_instance
theorem entry0 : good 0 := by decide +kernel
theorem entry1 : good 1 := by decide +kernel
theorem entry2 : good 2 := by decide +kernel
theorem entry3 : good 3 := by decide +kernel
theorem entry4 : good 4 := by decide +kernel
theorem entry5 : good 5 := by decide +kernel
theorem entry6 : good 6 := by decide +kernel
theorem entry7 : good 7 := by decide +kernel
theorem entry8 : good 8 := by decide +kernel
theorem entry9 : good 9 := by decide +kernel
theorem entry10 : good 10 := by decide +kernel
theorem entry11 : good 11 := by decide +kernel
theorem entry12 : good 12 := by decide +kernel
theorem entry13 : good 13 := by decide +kernel
theorem entry14 : good 14 := by decide +kernel
theorem entry15 : good 15 := by decide +kernel
theorem entry16 : good 16 := by decide +kernel
theorem entry17 : good 17 := by decide +kernel
theorem entry18 : good 18 := by decide +kernel
theorem entry19 : good 19 := by decide +kernel
theorem entry20 : good 20 := by decide +kernel
theorem entry21 : good 21 := by decide +kernel
theorem entry22 : good 22 := by decide +kernel
theorem entry23 : good 23 := by decide +kernel
theorem entry24 : good 24 := by decide +kernel
theorem entry25 : good 25 := by decide +kernel
theorem entry26 : good 26 := by decide +kernel
theorem entry27 : good 27 := by decide +kernel
theorem entry28 : good 28 := by decide +kernel
theorem entry29 : good 29 := by decide +kernel
theorem entry30 : good 30 := by decide +kernel
theorem entry31 : good 31 := by decide +kernel
theorem entry32 : good 32 := by decide +kernel
theorem entry33 : good 33 := by decide +kernel
theorem entry34 : good 34 := by decide +kernel
theorem entry35 : good 35 := by decide +kernel
theorem entry36 : good 36 := by decide +kernel
theorem entry37 : good 37 := by decide +kernel
theorem entry38 : good 38 := by decide +kernel
theorem entry39 : good 39 := by decide +kernel
theorem entry40 : good 40 := by decide +kernel
theorem entry41 : good 41 := by decide +kernel
theorem entry42 : good 42 := by decide +kernel
theorem entry43 : good 43 := by decide +kernel
theorem entry44 : good 44 := by decide +kernel
theorem entry45 : good 45 := by decide +kernel
theorem entry46 : good 46 := by decide +kernel
theorem entry47 : good 47 := by decide +kernel
theorem entry48 : good 48 := by decide +kernel
theorem entry49 : good 49 := by decide +kernel
theorem entry50 : good 50 := by decide +kernel
theorem entry51 : good 51 := by decide +kernel
theorem entry52 : good 52 := by decide +kernel
theorem entry53 : good 53 := by decide +kernel
theorem entry54 : good 54 := by decide +kernel
theorem entry55 : good 55 := by decide +kernel
theorem entry56 : good 56 := by decide +kernel
theorem entry57 : good 57 := by decide +kernel
theorem entry58 : good 58 := by decide +kernel
theorem entry59 : good 59 := by decide +kernel
theorem entry60 : good 60 := by decide +kernel
theorem entry61 : good 61 := by decide +kernel
theorem entry62 : good 62 := by decide +kernel
theorem entry63 : good 63 := by decide +kernel

theorem valid : Tables := by
  intro k
  have all : ∀ i : Idx, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by decide +kernel
  rcases all k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact entry0
  · exact entry1
  · exact entry2
  · exact entry3
  · exact entry4
  · exact entry5
  · exact entry6
  · exact entry7
  · exact entry8
  · exact entry9
  · exact entry10
  · exact entry11
  · exact entry12
  · exact entry13
  · exact entry14
  · exact entry15
  · exact entry16
  · exact entry17
  · exact entry18
  · exact entry19
  · exact entry20
  · exact entry21
  · exact entry22
  · exact entry23
  · exact entry24
  · exact entry25
  · exact entry26
  · exact entry27
  · exact entry28
  · exact entry29
  · exact entry30
  · exact entry31
  · exact entry32
  · exact entry33
  · exact entry34
  · exact entry35
  · exact entry36
  · exact entry37
  · exact entry38
  · exact entry39
  · exact entry40
  · exact entry41
  · exact entry42
  · exact entry43
  · exact entry44
  · exact entry45
  · exact entry46
  · exact entry47
  · exact entry48
  · exact entry49
  · exact entry50
  · exact entry51
  · exact entry52
  · exact entry53
  · exact entry54
  · exact entry55
  · exact entry56
  · exact entry57
  · exact entry58
  · exact entry59
  · exact entry60
  · exact entry61
  · exact entry62
  · exact entry63
end Relative.Packets.Short
