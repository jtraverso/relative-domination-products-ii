import Relative.Circuit
namespace Relative.Chip
open Bits Finset
variable {m : ℕ} (P : Config m)
def agree (k n b : ℕ) (g : Fin k → ℕ) : ℕ :=
  neg n (anyW (List.finRange k) (fun j => if b.testBit j.val then neg n (g j) else g j))
def inside (k n b : ℕ) (g : Fin k → ℕ) : ℕ :=
  neg n (anyW (List.finRange k) (fun j => if b.testBit j.val then 0 else g j))
def outside (k n b : ℕ) (g : Fin k → ℕ) : ℕ :=
  neg n (anyW (List.finRange k) (fun j => if b.testBit j.val then g j else 0))

theorem agreeSpec {k n i : ℕ} (lt : i < 2^n) (b : ℕ) (g : Fin k → ℕ) (s : Finset (Fin k))
    (e : ∀ j, sat i (g j) ↔ j ∈ s) : sat i (agree k n b g) ↔ s = S k b := by
  rw [agree,invert lt,anySpec,Finset.ext_iff]
  simp only [not_exists,List.mem_finRange,true_and]
  apply forall_congr';intro j
  cases d : b.testBit j.val <;> simp [S,d,invert lt,e]

theorem insideSpec {k n i : ℕ} (lt : i < 2^n) (b : ℕ) (g : Fin k → ℕ) :
    sat i (inside k n b g) ↔ ∀ j, sat i (g j) → j ∈ S k b := by
  rw [inside,invert lt,anySpec]
  simp only [not_exists,List.mem_finRange,true_and]
  apply forall_congr';intro j
  cases d : b.testBit j.val <;> simp [S,d]

theorem outsideSpec {k n i : ℕ} (lt : i < 2^n) (b : ℕ) (g : Fin k → ℕ) :
    sat i (outside k n b g) ↔ ∀ j ∈ S k b, ¬ sat i (g j) := by
  rw [outside,invert lt,anySpec]
  simp only [not_exists,List.mem_finRange,true_and]
  apply forall_congr';intro j
  cases d : b.testBit j.val <;> simp [S,d]

def matchesW (d : Sig) :=
  agree 5 (n m) d.o (occ P) &&& agree 5 (n m) d.f (freeW P) &&&
  inside 11 (n m) d.r (flag m) &&& outside 11 (n m) d.h (fun x => neg (n m) (hor P x)) &&&
  occ P d.c &&& miss P d.c

def violation :=
  more (n m) (total P) (cost m) 1 |||
  (bad P &&& neg (n m) (anyW P.data (matchesW P)))

def Fits (a : Node m) (d : Sig) :=
  O P a = S 5 d.o ∧ Free P a = S 5 d.f ∧ a.1 ⊆ S 11 d.r ∧
  (∀ x ∈ S 11 d.h, H P a x) ∧ d.c ∈ O P a ∧ d.c ∈ Need P a

theorem fitsSpec {a : Node m} {i : ℕ} (e : Enc a i) (d : Sig) :
    sat i (matchesW P d) ↔ Fits P a d := by
  simp only [matchesW,conj,agreeSpec e.lt _ _ _ (occSpec P e),
    agreeSpec e.lt _ _ _ (freeSpec P e),insideSpec e.lt,outsideSpec e.lt,e.real,
    invert e.lt,horSpec P e,not_not,occSpec P e,missSpec P e,Fits]
  simp only [and_assoc,Finset.subset_iff]

theorem soundTypes (v : violation P = 0) {a : Node m} (h : Valid P a) (b : Defect P a) :
    (O P a).card + (Free P a).card ≤ weightOf a + 1 ∧ ∃ d ∈ P.data, Fits P a d := by
  obtain ⟨i,e⟩ := encode P h
  have l : wt i (total P) ≤ 5 := small i _
  have no : ¬sat i (violation P) := by rw [v];exact zero _
  rw [violation,disj,conj,invert e.lt,anySpec,badSpec P e,moreSpec e.lt _ _ _ l,
    costSpec e,fullCount P e] at no
  simp only [fitsSpec P e,b,true_and,not_or,not_not,not_lt] at no
  exact no

def Guard := ∀ d ∈ P.data, ∀ x ∈ S 11 d.r, P.color x = d.c → x ∉ S 11 P.guard
def Compatible := ∀ d ∈ P.data, ∀ e ∈ P.data,
  (∀ c ∈ S 5 d.o, c ∉ S 5 e.f) → (∀ c ∈ S 5 e.o, c ∉ S 5 d.f) →
    (1 < (S 5 d.f ∩ S 5 e.f).card ∨
      (S 11 d.r ⊆ S 11 e.h ∧ S 11 e.r ⊆ S 11 d.h))
end Relative.Chip
