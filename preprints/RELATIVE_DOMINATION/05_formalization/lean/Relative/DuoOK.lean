import Relative.DuoCert
import Relative.SevenOK
namespace Relative.Packets.Duo
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
set_option Elab.async false
theorem entry0 : Cert 0 := by
  apply Cert.triple (Eight.v 0 0 3 0 1 2 1 2) (Eight.v 0 0 0 3 1 2 1 2) (Eight.v 0 1 0 1 2 2 3 2) <;> decide +kernel
theorem entry1 : Cert 1 := by
  have eq : matrix 1 = Short.matrix 1 := by funext i j; exact (show ∀ x y, matrix 1 x y = Short.matrix 1 x y by decide +kernel) i j
  refine .plain (Short.first 1) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 1).1
theorem entry2 : Cert 2 := by
  apply Cert.triple (Eight.v 3 0 0 0 1 2 1 2) (Eight.v 0 3 0 0 1 2 1 2) (Eight.v 0 0 3 0 1 2 1 2) <;> decide +kernel
theorem entry3 : Cert 3 := by
  apply Cert.triple (Eight.v 3 0 0 0 1 2 1 2) (Eight.v 0 3 0 0 1 2 1 2) (Eight.v 0 0 3 0 1 2 1 2) <;> decide +kernel
theorem entry4 : Cert 4 := by
  have eq : matrix 4 = Short.matrix 4 := by funext i j; exact (show ∀ x y, matrix 4 x y = Short.matrix 4 x y by decide +kernel) i j
  refine .plain (Short.first 4) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 4).1
theorem entry5 : Cert 5 := by
  have eq : matrix 5 = Short.matrix 5 := by funext i j; exact (show ∀ x y, matrix 5 x y = Short.matrix 5 x y by decide +kernel) i j
  refine .plain (Short.first 5) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 5).1
theorem entry6 : Cert 6 := by
  apply Cert.plain (Eight.v 0 1 2 0 1 2 1 2) <;> decide +kernel
theorem entry7 : Cert 7 := by
  have eq : matrix 7 = Short.matrix 6 := by funext i j; exact (show ∀ x y, matrix 7 x y = Short.matrix 6 x y by decide +kernel) i j
  refine .plain (Short.first 6) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 6).1
theorem entry8 : Cert 8 := by
  have eq : matrix 8 = Short.matrix 7 := by funext i j; exact (show ∀ x y, matrix 8 x y = Short.matrix 7 x y by decide +kernel) i j
  refine .plain (Short.first 7) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 7).1
theorem entry9 : Cert 9 := by
  have eq : matrix 9 = Short.matrix 8 := by funext i j; exact (show ∀ x y, matrix 9 x y = Short.matrix 8 x y by decide +kernel) i j
  refine .plain (Short.first 8) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 8).1
theorem entry10 : Cert 10 := by
  apply Cert.plain (Eight.v 0 2 0 1 2 0 1 2) <;> decide +kernel
theorem entry11 : Cert 11 := by
  have eq : matrix 11 = Short.matrix 9 := by funext i j; exact (show ∀ x y, matrix 11 x y = Short.matrix 9 x y by decide +kernel) i j
  refine .plain (Short.first 9) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 9).1
theorem entry12 : Cert 12 := by
  apply Cert.forced (Eight.v 0 3 0 1 0 1 2 2) (Eight.v 0 0 3 1 0 1 2 2) 0 6 5 <;> decide +kernel
theorem entry13 : Cert 13 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry14 : Cert 14 := by
  apply Cert.triple (Eight.v 0 0 1 3 2 0 1 2) (Eight.v 0 0 1 0 2 3 1 2) (Eight.v 0 1 0 0 2 1 3 2) <;> decide +kernel
theorem entry15 : Cert 15 := by
  apply Cert.plain (Eight.v 0 1 0 0 2 1 2 2) <;> decide +kernel
theorem entry16 : Cert 16 := by
  apply Cert.plain (Eight.v 0 1 0 0 1 1 2 2) <;> decide +kernel
theorem entry17 : Cert 17 := by
  have eq : matrix 17 = Short.matrix 11 := by funext i j; exact (show ∀ x y, matrix 17 x y = Short.matrix 11 x y by decide +kernel) i j
  refine .plain (Short.first 11) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 11).1
theorem entry18 : Cert 18 := by
  have eq : matrix 18 = Short.matrix 12 := by funext i j; exact (show ∀ x y, matrix 18 x y = Short.matrix 12 x y by decide +kernel) i j
  refine .plain (Short.first 12) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 12).1
theorem entry19 : Cert 19 := by
  have eq : matrix 19 = Short.matrix 13 := by funext i j; exact (show ∀ x y, matrix 19 x y = Short.matrix 13 x y by decide +kernel) i j
  refine .plain (Short.first 13) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 13).1
theorem entry20 : Cert 20 := by
  exact .last (by decide)
theorem entry21 : Cert 21 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry22 : Cert 22 := by
  have eq : matrix 22 = Short.matrix 14 := by funext i j; exact (show ∀ x y, matrix 22 x y = Short.matrix 14 x y by decide +kernel) i j
  refine .plain (Short.first 14) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 14).1
theorem entry23 : Cert 23 := by
  have eq : matrix 23 = Short.matrix 15 := by funext i j; exact (show ∀ x y, matrix 23 x y = Short.matrix 15 x y by decide +kernel) i j
  refine .plain (Short.first 15) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 15).1
theorem entry24 : Cert 24 := by
  apply Cert.forced (Eight.v 0 1 2 0 2 1 3 2) (Eight.v 0 1 2 0 2 1 2 3) 0 4 5 <;> decide +kernel
theorem entry25 : Cert 25 := by
  have eq : matrix 25 = Short.matrix 16 := by funext i j; exact (show ∀ x y, matrix 25 x y = Short.matrix 16 x y by decide +kernel) i j
  refine .plain (Short.first 16) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 16).1
theorem entry26 : Cert 26 := by
  have eq : matrix 26 = Short.matrix 17 := by funext i j; exact (show ∀ x y, matrix 26 x y = Short.matrix 17 x y by decide +kernel) i j
  refine .plain (Short.first 17) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 17).1
theorem entry27 : Cert 27 := by
  exact .last (by decide)
theorem entry28 : Cert 28 := by
  apply Cert.plain (Eight.v 0 1 0 2 0 1 1 2) <;> decide +kernel
theorem entry29 : Cert 29 := by
  have eq : matrix 29 = Short.matrix 18 := by funext i j; exact (show ∀ x y, matrix 29 x y = Short.matrix 18 x y by decide +kernel) i j
  refine .plain (Short.first 18) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 18).1
theorem entry30 : Cert 30 := by
  apply Cert.plain (Eight.v 0 1 1 0 1 2 2 2) <;> decide +kernel
theorem entry31 : Cert 31 := by
  apply Cert.plain (Eight.v 0 1 1 0 1 2 2 2) <;> decide +kernel
theorem entry32 : Cert 32 := by
  apply Cert.triple (Eight.v 0 0 1 3 2 0 1 2) (Eight.v 0 0 1 0 2 3 1 2) (Eight.v 0 1 0 0 2 1 3 2) <;> decide +kernel
theorem entry33 : Cert 33 := by
  have eq : matrix 33 = Short.matrix 20 := by funext i j; exact (show ∀ x y, matrix 33 x y = Short.matrix 20 x y by decide +kernel) i j
  refine .plain (Short.first 20) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 20).1
theorem entry34 : Cert 34 := by
  apply Cert.plain (Eight.v 0 0 1 2 0 0 1 2) <;> decide +kernel
theorem entry35 : Cert 35 := by
  have eq : matrix 35 = Short.matrix 21 := by funext i j; exact (show ∀ x y, matrix 35 x y = Short.matrix 21 x y by decide +kernel) i j
  refine .plain (Short.first 21) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 21).1
theorem entry36 : Cert 36 := by
  have eq : matrix 36 = Short.matrix 22 := by funext i j; exact (show ∀ x y, matrix 36 x y = Short.matrix 22 x y by decide +kernel) i j
  refine .plain (Short.first 22) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 22).1
theorem entry37 : Cert 37 := by
  have eq : matrix 37 = Short.matrix 23 := by funext i j; exact (show ∀ x y, matrix 37 x y = Short.matrix 23 x y by decide +kernel) i j
  refine .plain (Short.first 23) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 23).1
theorem entry38 : Cert 38 := by
  apply Cert.plain (Eight.v 1 0 0 1 0 1 2 2) <;> decide +kernel
theorem entry39 : Cert 39 := by
  apply Cert.plain (Eight.v 1 0 1 0 2 0 1 2) <;> decide +kernel
theorem entry40 : Cert 40 := by
  have eq : matrix 40 = Short.matrix 24 := by funext i j; exact (show ∀ x y, matrix 40 x y = Short.matrix 24 x y by decide +kernel) i j
  refine .plain (Short.first 24) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 24).1
theorem entry41 : Cert 41 := by
  exact .last (by decide)
theorem entry42 : Cert 42 := by
  have eq : matrix 42 = Short.matrix 25 := by funext i j; exact (show ∀ x y, matrix 42 x y = Short.matrix 25 x y by decide +kernel) i j
  refine .plain (Short.first 25) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 25).1
theorem entry43 : Cert 43 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry44 : Cert 44 := by
  apply Cert.plain (Eight.v 0 0 0 1 1 1 2 2) <;> decide +kernel
theorem entry45 : Cert 45 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry46 : Cert 46 := by
  have eq : matrix 46 = Short.matrix 26 := by funext i j; exact (show ∀ x y, matrix 46 x y = Short.matrix 26 x y by decide +kernel) i j
  refine .plain (Short.first 26) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 26).1
theorem entry47 : Cert 47 := by
  have eq : matrix 47 = Short.matrix 27 := by funext i j; exact (show ∀ x y, matrix 47 x y = Short.matrix 27 x y by decide +kernel) i j
  refine .plain (Short.first 27) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 27).1
theorem entry48 : Cert 48 := by
  apply Cert.plain (Eight.v 0 0 0 1 1 2 1 2) <;> decide +kernel
theorem entry49 : Cert 49 := by
  have eq : matrix 49 = Short.matrix 28 := by funext i j; exact (show ∀ x y, matrix 49 x y = Short.matrix 28 x y by decide +kernel) i j
  refine .plain (Short.first 28) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 28).1
theorem entry50 : Cert 50 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 1 1 2) <;> decide +kernel
theorem entry51 : Cert 51 := by
  have eq : matrix 51 = Short.matrix 29 := by funext i j; exact (show ∀ x y, matrix 51 x y = Short.matrix 29 x y by decide +kernel) i j
  refine .plain (Short.first 29) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 29).1
theorem entry52 : Cert 52 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 1 1 2) <;> decide +kernel
theorem entry53 : Cert 53 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 1 2 2) <;> decide +kernel
theorem entry54 : Cert 54 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry55 : Cert 55 := by
  apply Cert.plain (Eight.v 0 0 0 1 1 2 1 2) <;> decide +kernel
theorem entry56 : Cert 56 := by
  have eq : matrix 56 = Short.matrix 30 := by funext i j; exact (show ∀ x y, matrix 56 x y = Short.matrix 30 x y by decide +kernel) i j
  refine .plain (Short.first 30) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 30).1
theorem entry57 : Cert 57 := by
  apply Cert.plain (Eight.v 0 0 1 2 0 1 2 2) <;> decide +kernel
theorem entry58 : Cert 58 := by
  have eq : matrix 58 = Short.matrix 31 := by funext i j; exact (show ∀ x y, matrix 58 x y = Short.matrix 31 x y by decide +kernel) i j
  refine .plain (Short.first 31) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 31).1
theorem entry59 : Cert 59 := by
  have eq : matrix 59 = Short.matrix 32 := by funext i j; exact (show ∀ x y, matrix 59 x y = Short.matrix 32 x y by decide +kernel) i j
  refine .plain (Short.first 32) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 32).1
theorem entry60 : Cert 60 := by
  apply Cert.plain (Eight.v 0 0 1 2 0 1 2 2) <;> decide +kernel
theorem entry61 : Cert 61 := by
  apply Cert.plain (Eight.v 1 1 1 0 0 1 2 2) <;> decide +kernel
theorem entry62 : Cert 62 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry63 : Cert 63 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry64 : Cert 64 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry65 : Cert 65 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry66 : Cert 66 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry67 : Cert 67 := by
  apply Cert.triple (Eight.v 0 0 1 2 3 0 1 2) (Eight.v 0 0 1 2 0 3 1 2) (Eight.v 0 1 0 2 0 1 3 2) <;> decide +kernel
theorem entry68 : Cert 68 := by
  have eq : matrix 68 = Short.matrix 34 := by funext i j; exact (show ∀ x y, matrix 68 x y = Short.matrix 34 x y by decide +kernel) i j
  refine .plain (Short.first 34) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 34).1
theorem entry69 : Cert 69 := by
  have eq : matrix 69 = Short.matrix 35 := by funext i j; exact (show ∀ x y, matrix 69 x y = Short.matrix 35 x y by decide +kernel) i j
  refine .plain (Short.first 35) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 35).1
theorem entry70 : Cert 70 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry71 : Cert 71 := by
  have eq : matrix 71 = Short.matrix 36 := by funext i j; exact (show ∀ x y, matrix 71 x y = Short.matrix 36 x y by decide +kernel) i j
  refine .plain (Short.first 36) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 36).1
theorem entry72 : Cert 72 := by
  have eq : matrix 72 = Short.matrix 37 := by funext i j; exact (show ∀ x y, matrix 72 x y = Short.matrix 37 x y by decide +kernel) i j
  refine .plain (Short.first 37) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 37).1
theorem entry73 : Cert 73 := by
  apply Cert.forced (Eight.v 0 3 0 1 2 0 1 2) (Eight.v 0 0 3 1 2 0 1 2) 0 5 7 <;> decide +kernel
theorem entry74 : Cert 74 := by
  apply Cert.plain (Eight.v 0 1 2 0 0 1 1 2) <;> decide +kernel
theorem entry75 : Cert 75 := by
  have eq : matrix 75 = Short.matrix 38 := by funext i j; exact (show ∀ x y, matrix 75 x y = Short.matrix 38 x y by decide +kernel) i j
  refine .plain (Short.first 38) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 38).1
theorem entry76 : Cert 76 := by
  apply Cert.plain (Eight.v 0 0 1 0 0 1 2 2) <;> decide +kernel
theorem entry77 : Cert 77 := by
  apply Cert.plain (Eight.v 0 1 0 2 0 2 1 2) <;> decide +kernel
theorem entry78 : Cert 78 := by
  apply Cert.plain (Eight.v 0 1 0 2 0 1 1 2) <;> decide +kernel
theorem entry79 : Cert 79 := by
  apply Cert.plain (Eight.v 0 1 0 2 2 0 1 2) <;> decide +kernel
theorem entry80 : Cert 80 := by
  have eq : matrix 80 = Short.matrix 39 := by funext i j; exact (show ∀ x y, matrix 80 x y = Short.matrix 39 x y by decide +kernel) i j
  refine .plain (Short.first 39) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 39).1
theorem entry81 : Cert 81 := by
  apply Cert.plain (Eight.v 0 0 1 0 0 1 2 2) <;> decide +kernel
theorem entry82 : Cert 82 := by
  apply Cert.forced (Eight.v 0 1 3 0 2 0 1 2) (Eight.v 0 1 0 3 2 0 1 2) 0 1 7 <;> decide +kernel
theorem entry83 : Cert 83 := by
  apply Cert.plain (Eight.v 0 1 2 0 0 1 1 2) <;> decide +kernel
theorem entry84 : Cert 84 := by
  apply Cert.forced (Eight.v 0 1 2 3 0 0 1 2) (Eight.v 0 1 2 0 3 0 1 2) 0 1 7 <;> decide +kernel
theorem entry85 : Cert 85 := by
  apply Cert.forced (Eight.v 0 1 1 2 0 3 1 2) (Eight.v 0 1 1 2 0 1 3 2) 0 1 7 <;> decide +kernel
theorem entry86 : Cert 86 := by
  apply Cert.plain (Eight.v 0 1 1 2 0 2 1 2) <;> decide +kernel
theorem entry87 : Cert 87 := by
  apply Cert.plain (Eight.v 0 1 0 2 0 1 1 2) <;> decide +kernel
theorem entry88 : Cert 88 := by
  apply Cert.plain (Eight.v 0 1 1 0 2 0 1 2) <;> decide +kernel
theorem entry89 : Cert 89 := by
  have eq : matrix 89 = Short.matrix 41 := by funext i j; exact (show ∀ x y, matrix 89 x y = Short.matrix 41 x y by decide +kernel) i j
  refine .plain (Short.first 41) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 41).1
theorem entry90 : Cert 90 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 2 1 2) <;> decide +kernel
theorem entry91 : Cert 91 := by
  have eq : matrix 91 = Short.matrix 42 := by funext i j; exact (show ∀ x y, matrix 91 x y = Short.matrix 42 x y by decide +kernel) i j
  refine .plain (Short.first 42) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 42).1
theorem entry92 : Cert 92 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 1 2 2) <;> decide +kernel
theorem entry93 : Cert 93 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry94 : Cert 94 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 1 1 2) <;> decide +kernel
theorem entry95 : Cert 95 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 1 1 2) <;> decide +kernel
theorem entry96 : Cert 96 := by
  apply Cert.plain (Eight.v 0 0 0 1 1 2 1 2) <;> decide +kernel
theorem entry97 : Cert 97 := by
  have eq : matrix 97 = Short.matrix 43 := by funext i j; exact (show ∀ x y, matrix 97 x y = Short.matrix 43 x y by decide +kernel) i j
  refine .plain (Short.first 43) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 43).1
theorem entry98 : Cert 98 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry99 : Cert 99 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 1 2 2) <;> decide +kernel
theorem entry100 : Cert 100 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry101 : Cert 101 := by
  have eq : matrix 101 = Short.matrix 44 := by funext i j; exact (show ∀ x y, matrix 101 x y = Short.matrix 44 x y by decide +kernel) i j
  refine .plain (Short.first 44) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 44).1
theorem entry102 : Cert 102 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry103 : Cert 103 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 1 1 2) <;> decide +kernel
theorem entry104 : Cert 104 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry105 : Cert 105 := by
  apply Cert.triple (Eight.v 0 0 1 2 3 0 1 2) (Eight.v 0 0 1 2 0 3 1 2) (Eight.v 0 1 0 2 0 1 3 2) <;> decide +kernel
theorem entry106 : Cert 106 := by
  apply Cert.plain (Eight.v 0 0 1 0 0 2 1 2) <;> decide +kernel
theorem entry107 : Cert 107 := by
  have eq : matrix 107 = Short.matrix 46 := by funext i j; exact (show ∀ x y, matrix 107 x y = Short.matrix 46 x y by decide +kernel) i j
  refine .plain (Short.first 46) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 46).1
theorem entry108 : Cert 108 := by
  apply Cert.plain (Eight.v 0 0 1 2 2 0 1 2) <;> decide +kernel
theorem entry109 : Cert 109 := by
  have eq : matrix 109 = Short.matrix 47 := by funext i j; exact (show ∀ x y, matrix 109 x y = Short.matrix 47 x y by decide +kernel) i j
  refine .plain (Short.first 47) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 47).1
theorem entry110 : Cert 110 := by
  apply Cert.plain (Eight.v 0 0 1 0 0 2 1 2) <;> decide +kernel
theorem entry111 : Cert 111 := by
  have eq : matrix 111 = Short.matrix 48 := by funext i j; exact (show ∀ x y, matrix 111 x y = Short.matrix 48 x y by decide +kernel) i j
  refine .plain (Short.first 48) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 48).1
theorem entry112 : Cert 112 := by
  apply Cert.plain (Eight.v 1 1 1 0 2 0 1 2) <;> decide +kernel
theorem entry113 : Cert 113 := by
  apply Cert.plain (Eight.v 1 1 1 0 2 0 1 2) <;> decide +kernel
theorem entry114 : Cert 114 := by
  apply Cert.plain (Eight.v 0 0 1 2 0 2 1 2) <;> decide +kernel
theorem entry115 : Cert 115 := by
  apply Cert.plain (Eight.v 0 0 1 2 0 2 1 2) <;> decide +kernel
theorem entry116 : Cert 116 := by
  have eq : matrix 116 = Short.matrix 49 := by funext i j; exact (show ∀ x y, matrix 116 x y = Short.matrix 49 x y by decide +kernel) i j
  refine .plain (Short.first 49) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 49).1
theorem entry117 : Cert 117 := by
  have eq : matrix 117 = Short.matrix 50 := by funext i j; exact (show ∀ x y, matrix 117 x y = Short.matrix 50 x y by decide +kernel) i j
  refine .plain (Short.first 50) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 50).1
theorem entry118 : Cert 118 := by
  apply Cert.plain (Eight.v 0 1 1 0 0 1 2 2) <;> decide +kernel
theorem entry119 : Cert 119 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry120 : Cert 120 := by
  have eq : matrix 120 = Short.matrix 51 := by funext i j; exact (show ∀ x y, matrix 120 x y = Short.matrix 51 x y by decide +kernel) i j
  refine .plain (Short.first 51) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 51).1
theorem entry121 : Cert 121 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry122 : Cert 122 := by
  apply Cert.plain (Eight.v 0 1 1 2 0 1 2 2) <;> decide +kernel
theorem entry123 : Cert 123 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry124 : Cert 124 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry125 : Cert 125 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry126 : Cert 126 := by
  apply Cert.plain (Eight.v 1 1 1 0 2 0 1 2) <;> decide +kernel
theorem entry127 : Cert 127 := by
  have eq : matrix 127 = Short.matrix 52 := by funext i j; exact (show ∀ x y, matrix 127 x y = Short.matrix 52 x y by decide +kernel) i j
  refine .plain (Short.first 52) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 52).1
theorem entry128 : Cert 128 := by
  apply Cert.plain (Eight.v 0 1 2 0 2 0 1 2) <;> decide +kernel
theorem entry129 : Cert 129 := by
  have eq : matrix 129 = Short.matrix 53 := by funext i j; exact (show ∀ x y, matrix 129 x y = Short.matrix 53 x y by decide +kernel) i j
  refine .plain (Short.first 53) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 53).1
theorem entry130 : Cert 130 := by
  apply Cert.forced (Eight.v 0 1 2 1 0 3 1 2) (Eight.v 0 1 2 1 0 1 3 2) 0 1 7 <;> decide +kernel
theorem entry131 : Cert 131 := by
  apply Cert.plain (Eight.v 0 1 1 0 0 2 1 2) <;> decide +kernel
theorem entry132 : Cert 132 := by
  have eq : matrix 132 = Short.matrix 54 := by funext i j; exact (show ∀ x y, matrix 132 x y = Short.matrix 54 x y by decide +kernel) i j
  refine .plain (Short.first 54) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 54).1
theorem entry133 : Cert 133 := by
  apply Cert.plain (Eight.v 0 1 2 0 0 0 1 2) <;> decide +kernel
theorem entry134 : Cert 134 := by
  apply Cert.plain (Eight.v 0 1 2 0 0 0 1 2) <;> decide +kernel
theorem entry135 : Cert 135 := by
  apply Cert.plain (Eight.v 0 0 1 0 0 1 2 2) <;> decide +kernel
theorem entry136 : Cert 136 := by
  have eq : matrix 136 = Short.matrix 55 := by funext i j; exact (show ∀ x y, matrix 136 x y = Short.matrix 55 x y by decide +kernel) i j
  refine .plain (Short.first 55) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 55).1
theorem entry137 : Cert 137 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 1 2 2) <;> decide +kernel
theorem entry138 : Cert 138 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry139 : Cert 139 := by
  have eq : matrix 139 = Short.matrix 56 := by funext i j; exact (show ∀ x y, matrix 139 x y = Short.matrix 56 x y by decide +kernel) i j
  refine .plain (Short.first 56) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 56).1
theorem entry140 : Cert 140 := by
  have eq : matrix 140 = Short.matrix 57 := by funext i j; exact (show ∀ x y, matrix 140 x y = Short.matrix 57 x y by decide +kernel) i j
  refine .plain (Short.first 57) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 57).1
theorem entry141 : Cert 141 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry142 : Cert 142 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 1 1 2) <;> decide +kernel
theorem entry143 : Cert 143 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 1 2 2) <;> decide +kernel
theorem entry144 : Cert 144 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 0 1 2) <;> decide +kernel
theorem entry145 : Cert 145 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry146 : Cert 146 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 0 1 2) <;> decide +kernel
theorem entry147 : Cert 147 := by
  apply Cert.plain (Eight.v 0 0 1 0 0 2 1 2) <;> decide +kernel
theorem entry148 : Cert 148 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 1 2 2) <;> decide +kernel
theorem entry149 : Cert 149 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 0 1 2) <;> decide +kernel
theorem entry150 : Cert 150 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 2 1 2) <;> decide +kernel
theorem entry151 : Cert 151 := by
  apply Cert.triple (Eight.v 0 0 1 2 3 0 1 2) (Eight.v 0 0 1 2 0 3 1 2) (Eight.v 0 1 0 2 0 1 3 2) <;> decide +kernel
theorem entry152 : Cert 152 := by
  apply Cert.plain (Eight.v 0 1 0 0 0 1 2 2) <;> decide +kernel
theorem entry153 : Cert 153 := by
  apply Cert.plain (Eight.v 0 0 0 2 1 0 1 2) <;> decide +kernel
theorem entry154 : Cert 154 := by
  have eq : matrix 154 = Short.matrix 59 := by funext i j; exact (show ∀ x y, matrix 154 x y = Short.matrix 59 x y by decide +kernel) i j
  refine .plain (Short.first 59) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 59).1
theorem entry155 : Cert 155 := by
  apply Cert.plain (Eight.v 1 1 1 2 0 0 1 2) <;> decide +kernel
theorem entry156 : Cert 156 := by
  apply Cert.plain (Eight.v 0 1 0 0 0 1 2 2) <;> decide +kernel
theorem entry157 : Cert 157 := by
  have eq : matrix 157 = Short.matrix 60 := by funext i j; exact (show ∀ x y, matrix 157 x y = Short.matrix 60 x y by decide +kernel) i j
  refine .plain (Short.first 60) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 60).1
theorem entry158 : Cert 158 := by
  apply Cert.plain (Eight.v 0 1 2 0 0 1 2 2) <;> decide +kernel
theorem entry159 : Cert 159 := by
  apply Cert.plain (Eight.v 0 1 2 0 0 1 2 2) <;> decide +kernel
theorem entry160 : Cert 160 := by
  apply Cert.forced (Eight.v 0 1 2 2 0 1 3 2) (Eight.v 0 1 2 2 0 1 2 3) 0 2 5 <;> decide +kernel
theorem entry161 : Cert 161 := by
  apply Cert.plain (Eight.v 0 1 2 2 0 1 2 2) <;> decide +kernel
theorem entry162 : Cert 162 := by
  apply Cert.plain (Eight.v 0 1 0 0 0 1 2 2) <;> decide +kernel
theorem entry163 : Cert 163 := by
  have eq : matrix 163 = Short.matrix 61 := by funext i j; exact (show ∀ x y, matrix 163 x y = Short.matrix 61 x y by decide +kernel) i j
  refine .plain (Short.first 61) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 61).1
theorem entry164 : Cert 164 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
theorem entry165 : Cert 165 := by
  apply Cert.plain (Eight.v 0 1 0 2 0 1 2 2) <;> decide +kernel
theorem entry166 : Cert 166 := by
  apply Cert.plain (Eight.v 0 0 1 0 2 0 1 2) <;> decide +kernel
theorem entry167 : Cert 167 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry168 : Cert 168 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry169 : Cert 169 := by
  apply Cert.triple (Eight.v 0 0 1 2 3 0 1 2) (Eight.v 0 0 1 2 0 3 1 2) (Eight.v 0 1 0 2 0 1 3 2) <;> decide +kernel
theorem entry170 : Cert 170 := by
  apply Cert.plain (Eight.v 1 0 1 2 0 0 1 2) <;> decide +kernel
theorem entry171 : Cert 171 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry172 : Cert 172 := by
  have eq : matrix 172 = Short.matrix 63 := by funext i j; exact (show ∀ x y, matrix 172 x y = Short.matrix 63 x y by decide +kernel) i j
  refine .plain (Short.first 63) ?_ (by decide +kernel)
  rw [eq]
  exact (Short.valid 63).1
theorem entry173 : Cert 173 := by
  apply Cert.plain (Eight.v 0 0 1 2 0 1 1 2) <;> decide +kernel
theorem entry174 : Cert 174 := by
  apply Cert.plain (Eight.v 0 0 0 0 1 2 1 2) <;> decide +kernel
theorem entry175 : Cert 175 := by
  apply Cert.plain (Eight.v 0 0 0 1 0 2 1 2) <;> decide +kernel
theorem entry176 : Cert 176 := by
  apply Cert.plain (Eight.v 0 0 0 1 2 0 1 2) <;> decide +kernel
set_option synthInstance.maxSize 12000
theorem valid (k : Idx) : Cert k := by
  have all : ∀ i : Idx, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 := by decide +kernel
  rcases all k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact entry64
  · exact entry65
  · exact entry66
  · exact entry67
  · exact entry68
  · exact entry69
  · exact entry70
  · exact entry71
  · exact entry72
  · exact entry73
  · exact entry74
  · exact entry75
  · exact entry76
  · exact entry77
  · exact entry78
  · exact entry79
  · exact entry80
  · exact entry81
  · exact entry82
  · exact entry83
  · exact entry84
  · exact entry85
  · exact entry86
  · exact entry87
  · exact entry88
  · exact entry89
  · exact entry90
  · exact entry91
  · exact entry92
  · exact entry93
  · exact entry94
  · exact entry95
  · exact entry96
  · exact entry97
  · exact entry98
  · exact entry99
  · exact entry100
  · exact entry101
  · exact entry102
  · exact entry103
  · exact entry104
  · exact entry105
  · exact entry106
  · exact entry107
  · exact entry108
  · exact entry109
  · exact entry110
  · exact entry111
  · exact entry112
  · exact entry113
  · exact entry114
  · exact entry115
  · exact entry116
  · exact entry117
  · exact entry118
  · exact entry119
  · exact entry120
  · exact entry121
  · exact entry122
  · exact entry123
  · exact entry124
  · exact entry125
  · exact entry126
  · exact entry127
  · exact entry128
  · exact entry129
  · exact entry130
  · exact entry131
  · exact entry132
  · exact entry133
  · exact entry134
  · exact entry135
  · exact entry136
  · exact entry137
  · exact entry138
  · exact entry139
  · exact entry140
  · exact entry141
  · exact entry142
  · exact entry143
  · exact entry144
  · exact entry145
  · exact entry146
  · exact entry147
  · exact entry148
  · exact entry149
  · exact entry150
  · exact entry151
  · exact entry152
  · exact entry153
  · exact entry154
  · exact entry155
  · exact entry156
  · exact entry157
  · exact entry158
  · exact entry159
  · exact entry160
  · exact entry161
  · exact entry162
  · exact entry163
  · exact entry164
  · exact entry165
  · exact entry166
  · exact entry167
  · exact entry168
  · exact entry169
  · exact entry170
  · exact entry171
  · exact entry172
  · exact entry173
  · exact entry174
  · exact entry175
  · exact entry176
end Relative.Packets.Duo
