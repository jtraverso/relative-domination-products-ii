import Relative.FreeCheck
namespace Relative.FreeFive
open Bits Finset
open scoped Classical
noncomputable section
variable {Y : Type} (g : Y → X → Prop)
abbrev Node (Y : Type) := State X Y
def O (a : Node Y) := a.1.image col
def switch (a : Node Y) :=
  weightOf a = 3 ∧ a.2.card = 1 ∧ (7 ∈ a.1 ∨ 1 ∈ a.1)
def pick (a : Node Y) (n : Finset C) : C :=
  if switch a ∧ 0 ∈ n then 0 else if 7 ∈ a.1 then 3 else 4

def good (a : Node Y) (t Q : Finset C) :=
  O a ⊆ Q ∧ t ⊆ Q ∧ Q.card = weightOf a ∧
    (a.2.card = 1 → weightOf a ≤ 2 → guard t Q ((sys g).horizontal a) ∧
      (2 ≤ Q.card → 3 ∉ Q → 4 ∉ Q → 0 ∈ Q → 0 ∈ O a ∪ t))
def fill (a : Node Y) (t : Finset C) :=
  if h : ∃ Q, good g a t Q then h.choose else ∅
def table := (sys g).library col pick (fill g)

structure Enc (a : Node Y) (i : ℕ) : Prop where
  lt : i < 2^20
  row : ∀ x, sat i (flag x) ↔ x ∈ a.1
  exterior : ∀ x, sat i (ext x) ↔ ∃ j ∈ a.2, g j x

variable {a : Node Y} {i : ℕ}
theorem low (v : (table g).valid a) (x) (hx : x ∈ a.1) : x.val < 9 := by
  have iso : ∀ x : X, 9 ≤ x.val → ∀ y : X, (base x).testBit y.val = true → y = x :=
    by decide +kernel
  obtain ⟨y,t,d,_⟩ := v.2.1 x hx
  exact Nat.lt_of_not_ge fun w => d (iso x w y t)

theorem encode (v : (table g).valid a) : ∃ i, Enc g a i := by
  have lo := low g v
  let f (j : ℕ) : Prop :=
    if u : j < 9 then (⟨j,by omega⟩ : X) ∈ a.1
    else if t : j-9 < 11 then ∃ k ∈ a.2, g k ⟨j-9,t⟩ else False
  obtain ⟨i,b,e⟩ := realize 20 f
  refine ⟨i,b,?_,?_⟩
  · intro x
    unfold flag
    by_cases d : x.val < 9
    · rw [if_pos d,e _ (by omega)]
      simp [f,d]
    · simp [d,show x ∉ a.1 from fun k => d (lo _ k)]
  · intro x
    rw [ext,e _ (by omega)]
    simp [f,show ¬ 9+x.val < 9 by omega]

theorem unblocked (safe : Safe g) (e : Enc g a i) : ¬ sat i (blocked a.2.card) := by
  unfold blocked
  split
  next z =>
    rw [anySpec]
    rintro ⟨x,_,t⟩
    obtain ⟨j,m,_⟩ := (e.exterior x).mp t
    simp [card_eq_zero.mp z] at m
  next =>
    rw [anySpec]
    rintro ⟨l,m,t⟩
    split at t
    next h =>
      obtain ⟨x,n,f⟩ := safe a.2 l (shortOK _ m) h
      rw [invert e.lt,anySpec] at t
      exact t ⟨x,List.mem_finRange x,by rw [if_neg f,invert e.lt,e.exterior];exact n⟩
    next => exact zero i t

theorem occSpec (e : Enc g a i) (c) : sat i (occ c) ↔ c ∈ O a := by
  rw [occ,anySpec,O,mem_image]
  simp only [rows,List.mem_finRange,true_and]
  apply exists_congr;intro x
  by_cases b : col x = c <;> simp [b,e.row]

theorem horSpec (e : Enc g a i) (x) : sat i (hor x) ↔ (table g).hor a x := by
  rw [hor,disj,anySpec,e.exterior]
  change _ ↔ (∃ j ∈ a.1, (base j).testBit x.val = true) ∨ ∃ j ∈ a.2, g j x
  simp only [rows,List.mem_finRange,true_and]
  apply or_congr_left
  apply exists_congr;intro j
  cases (base j).testBit x.val <;> simp [e.row]

theorem missSpec (e : Enc g a i) (c) : sat i (miss c) ↔ c ∈ (table g).need a := by
  simp only [miss,anySpec,Table.need,mem_filter]
  simp only [rows,List.mem_finRange,mem_univ,true_and]
  apply exists_congr;intro x
  change _ ↔ col x = c ∧ _
  by_cases b : col x = c <;> simp [b,invert e.lt,horSpec g e]

theorem vacSpec (e : Enc g a i) (c) : sat i (vacant c) ↔ c ∈ (table g).free a := by
  rw [vacant,invert e.lt,disj,occSpec g e,missSpec g e,Table.free,mem_sdiff,mem_union]
  exact ⟨fun h => ⟨mem_univ c,h⟩,fun h => h.2⟩

theorem fullCount (e : Enc g a i) :
    wt i total = (O a).card + ((table g).free a).card := by
  have d : Disjoint (O a) ((table g).free a) := disjoint_left.mpr fun _ u t =>
    (mem_sdiff.mp t).2 (mem_union_left _ u)
  rw [← card_union_of_disjoint d]
  apply weight i colors _ _ (List.nodup_finRange _) (List.toFinset_finRange _)
  intro c; simp [vacSpec g e,occSpec g e]

def Twin (a : Node Y) :=
  (7 ∈ a.1 ∧ 3 ∈ (table g).need a ∧ 4 ∈ (table g).free a) ∨
  (8 ∈ a.1 ∧ 4 ∈ (table g).need a ∧ 3 ∈ (table g).free a)
def Tight (a : Node Y) :=
  (7 ∈ a.1 ∧ 0 ∈ a.1 ∧ 1 ∈ (table g).free a) ∨
  (8 ∈ a.1 ∧ 1 ∈ a.1 ∧ 2 ∈ (table g).free a) ∨
  (8 ∈ a.1 ∧ 0 ∈ a.1 ∧ 1 ∈ (table g).free a) ∨
  (8 ∈ a.1 ∧ 5 ∈ a.1 ∧ 0 ∈ (table g).free a)
def Kind (a : Node Y) :=
  1 ≤ a.2.card ∧ 3 ≤ weightOf a ∧ Twin g a ∧
    (weightOf a = 3 → a.2.card = 1 → Tight g a)

theorem sound (safe : Safe g) (v : (table g).valid a) :
    (O a).card + ((table g).free a).card ≤ weightOf a + 1 ∧
    ((table g).exceptional a → Kind g a) := by
  obtain ⟨i,e⟩ := encode g v
  have lt : a.1.card + a.2.card < 5 := v.1
  have no : ¬ sat i (violation a.2.card) := by
    rw [check ⟨a.2.card,by omega⟩];exact zero _
  have cnt : wt i cost = a.1.card :=
    weight i rows flag a.1 (List.nodup_finRange _) (List.toFinset_finRange _) e.row
  have le : wt i total ≤ 5 := by
    unfold total wt
    exact List.countP_le_length.trans (by simp [colors])
  rw [violation,conj,conj,invert e.lt,invert e.lt,geSpec e.lt,cnt,disj,conj,
    moreSpec e.lt _ _ _ le,moreSpec e.lt _ _ _ le,cnt,fullCount g e,invert e.lt] at no
  have h := unblocked g safe e
  have l : ¬ 5-a.2.card ≤ a.1.card := by omega
  simp only [h,l,not_false_eq_true,true_and,not_or,not_lt] at no
  refine ⟨by unfold weightOf; omega,?_⟩
  intro ex
  have less : a.1.card + a.2.card < (O a).card + ((table g).free a).card := ex
  have ok := not_not.mp (fun n => no.2 ⟨less,n⟩)
  rw [shape,conj,conj,conj,geSpec e.lt,cnt] at ok
  obtain ⟨⟨⟨big,num⟩,tw⟩,last⟩ := ok
  have ge1 : 1 ≤ a.2.card := by
    split at big
    · assumption
    exact (zero _ big).elim
  refine ⟨ge1,by unfold weightOf;omega,?_,?_⟩
  · simpa only [Twin,twin,disj,conj,missSpec g e,vacSpec g e,e.row,and_assoc] using tw
  · intro w m
    rw [if_pos m,disj,geSpec e.lt,cnt] at last
    unfold weightOf at w
    simpa only [Tight,tight,disj,conj,vacSpec g e,e.row,and_assoc,or_assoc] using
      last.resolve_left (by omega)
end
end Relative.FreeFive
