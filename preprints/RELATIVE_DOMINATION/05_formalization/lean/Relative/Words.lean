import Relative.Basic
namespace Relative.Bits
open Finset

/-- A word has one bit for every choice of the n input flags. -/
def full (n : ℕ) : ℕ := (1 <<< (1 <<< n)) - 1
def neg (n x : ℕ) := full n ^^^ x
def sat (i x : ℕ) : Prop := x.testBit i = true

@[simp] theorem conj (i x y : ℕ) : sat i (x &&& y) ↔ sat i x ∧ sat i y := by
  simp [sat,Nat.testBit_and]
@[simp] theorem disj (i x y : ℕ) : sat i (x ||| y) ↔ sat i x ∨ sat i y := by
  simp [sat,Nat.testBit_or]
@[simp] theorem zero (i : ℕ) : ¬ sat i 0 := by simp [sat]
theorem fullSpec (n i : ℕ) : sat i (full n) ↔ i < 2^n := by
  simp [sat,full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
theorem invert {n i : ℕ} (h : i < 2^n) (x : ℕ) : sat i (neg n x) ↔ ¬sat i x := by
  have t := (fullSpec _ _).2 h
  unfold sat at *
  simp [neg,Nat.testBit_xor,t]

def input : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,j =>
    if j=n then full n <<< (1 <<< n)
    else let x := input n j
         (x &&& full n) ||| (x <<< (1 <<< n))

theorem realize (n : ℕ) (f : ℕ → Prop) :
    ∃ i < 2^n, ∀ j < n, sat i (input n j) ↔ f j := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨i,h,b⟩ := ih
    have eq : (1 <<< n : ℕ) = 2^n := by simp [Nat.shiftLeft_eq]
    have lift (x : ℕ) : sat (i+2^n) (x <<< (1 <<< n)) ↔ sat i x := by
      simp [eq,sat,Nat.testBit_shiftLeft]
    have low (x : ℕ) : ¬sat i (x <<< (1 <<< n)) := by
      simp [eq,sat,Nat.testBit_shiftLeft,Nat.not_le.mpr h]
    by_cases p : f n
    · refine ⟨i+2^n,by rw [Nat.pow_succ];omega,?_⟩
      intro j hj
      rw [input]
      by_cases e : j=n
      · subst j; rw [if_pos rfl,lift,fullSpec];exact iff_of_true h p
      · rw [if_neg e];simp only [disj,conj,fullSpec,lift,b j (by omega)]
        simp
    · refine ⟨i,by rw [Nat.pow_succ];omega,?_⟩
      intro j hj
      rw [input]
      by_cases e : j=n
      · subst j; simp [p,low]
      · rw [if_neg e];simp only [disj,conj,fullSpec,low,b j (by omega)];simp [h]

def anyW {α : Type} (xs : List α) (g : α → ℕ) : ℕ :=
  xs.foldr (fun a b => g a ||| b) 0

theorem anySpec {α : Type} (xs : List α) (g : α → ℕ) (i) :
    sat i (anyW xs g) ↔ ∃ x ∈ xs, sat i (g x) := by
  induction xs with
  | nil => simp [anyW]
  | cons a l ih =>
    change sat i (g a ||| anyW l g) ↔ _
    simp [ih]

def ge (n : ℕ) : List ℕ → ℕ → ℕ
  | _,0 => full n
  | [],_+1 => 0
  | x::xs,k+1 => ge n xs (k+1) ||| (x &&& ge n xs k)

def wt (i : ℕ) (l : List ℕ) := l.countP (fun x => x.testBit i)

theorem geSpec {n i : ℕ} (h : i < 2^n) (l) (k) : sat i (ge n l k) ↔ k ≤ wt i l := by
  induction l generalizing k with
  | nil => cases k <;> simp [ge,fullSpec,h,wt]
  | cons x l ih =>
    cases k with
    | zero => simp [ge,fullSpec,h]
    | succ k =>
      rw [ge,disj,conj,ih,ih]
      simp only [wt,List.countP_cons,sat]
      cases x.testBit i <;> simp; omega

theorem weight {α : Type} [Fintype α] [DecidableEq α] (i) (l : List α) (f : α → ℕ)
    (s : Finset α) (nd : l.Nodup) (all : l.toFinset = univ) (e : ∀ x, sat i (f x) ↔ x ∈ s) :
    wt i (l.map f) = s.card := by
  have w : (l.filter (fun x => (f x).testBit i)).toFinset = s := by
    rw [List.toFinset_filter,all]
    ext x
    simp [← e x,sat]
  unfold wt
  rw [List.countP_map,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nd.filter _)]
  exact congrArg Finset.card w

def more (n : ℕ) (l r : List ℕ) (d : ℕ) :=
  anyW [1,2,3,4,5] fun k => ge n l k &&& neg n (ge n r (k-d))
theorem moreSpec {n i : ℕ} (hi : i < 2^n) (l r : List ℕ) (d : ℕ) (le : wt i l ≤ 5) :
    sat i (more n l r d) ↔ wt i r + d < wt i l := by
  rw [more,anySpec]
  simp only [conj,invert hi,geSpec hi]
  constructor
  · rintro ⟨k,_,h,t⟩;omega
  · intro h
    exact ⟨wt i l,by simp;omega,le_rfl,by omega⟩

end Relative.Bits
