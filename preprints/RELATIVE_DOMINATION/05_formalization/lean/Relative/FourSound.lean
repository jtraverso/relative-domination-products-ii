import Relative.FourWords
namespace Relative.Four
open Bits Finset
open scoped Classical
noncomputable section
variable {Y : Type} (g : Y → X → Prop)
abbrev Node (Y : Type) := State X Y
def O (a : Node Y) := a.1.image col
def pick (a : Node Y) (_ : Finset C) : C := if 0 ∈ O a then 0 else 1
def fill (a : Node Y) (t : Finset C) :=
  if (O a).card + t.card < weightOf a then insert 3 (O a ∪ t) else O a ∪ t
def table := (sys g).library col pick fill

structure Enc (a : Node Y) (i : ℕ) : Prop where
  lt : i < 2^17
  row : ∀ x, sat i (flag x) ↔ x ∈ a.1
  exterior : ∀ x, sat i (ext x) ↔ ∃ j ∈ a.2, g j x

variable {a : Node Y} {i : ℕ}
theorem encode (v : (table g).valid a) : ∃ i, Enc g a i := by
  have iso : ∀ x : X, 8 ≤ x.val → ∀ y : X, (base x).testBit y.val = true → y = x :=
    by decide +kernel
  have lo (x) (hx : x ∈ a.1) : x.val < 8 := by
    obtain ⟨y,t,d,_⟩ := v.2.1 x hx
    exact Nat.lt_of_not_ge fun w => d (iso x w y t)
  let f (j : ℕ) : Prop :=
    if u : j < 8 then (⟨j,by omega⟩ : X) ∈ a.1
    else if t : j-8 < 9 then ∃ k ∈ a.2, g k ⟨j-8,t⟩ else False
  obtain ⟨i,b,e⟩ := realize 17 f
  refine ⟨i,b,?_,?_⟩
  · intro x
    unfold flag
    by_cases d : x.val < 8
    · rw [if_pos d,e _ (by omega)]
      simp [f,d]
    · simp [d,show x ∉ a.1 from fun k => d (lo _ k)]
  · intro x
    rw [ext,e _ (by omega)]
    simp [f,show ¬ 8+x.val < 8 by omega]

theorem unblocked (safe : Light g) (e : Enc g a i) : ¬ sat i (blocked a.2.card) := by
  unfold blocked
  split
  next z =>
    rw [anySpec]
    rintro ⟨x,_,t⟩
    obtain ⟨j,m,_⟩ := (e.exterior x).mp t
    simp [card_eq_zero.mp z] at m
  next =>
    rw [disj,anySpec]
    rintro (z|⟨l,m,t⟩)
    · split at z
      next one =>
        obtain ⟨j,m⟩ := card_eq_one.mp one
        simp only [forbidden,disj,conj,e.exterior,m,mem_singleton,exists_eq_left,
          and_assoc] at z
        exact z.elim (safe.2 j).1 (safe.2 j).2
      next => exact zero i z
    split at t
    next h =>
      obtain ⟨x,n,f⟩ := safe.1 a.2 l (shortOK _ m) h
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

def Kind (a : Node Y) :=
  (0 ∈ O a ∧ 0 ∈ (table g).need a ∧ 1 ∈ (table g).free a ∧
    3 ∈ (table g).free a ∧ 5 ∉ a.1) ∨
  (1 ∈ O a ∧ 1 ∈ (table g).need a ∧ 0 ∈ (table g).free a ∧
    3 ∈ (table g).free a ∧ 2 ∉ a.1 ∧ 7 ∉ a.1)
def Guard (a : Node Y) :=
  weightOf a ≤ 1 → (weightOf a = 0 ∨ 2 ∈ O a ∨ 2 ∈ (table g).free a) →
    ¬ (table g).hor a 5 ∧ ¬ ((table g).hor a 2 ∧ (table g).hor a 7)

theorem sound (safe : Light g) (v : (table g).valid a) :
    (O a).card + ((table g).free a).card ≤ weightOf a + 1 ∧
    ((table g).exceptional a → Kind g a) ∧ Guard g a := by
  obtain ⟨i,e⟩ := encode g v
  have lt : a.1.card + a.2.card < 4 := v.1
  have no : ¬ sat i (violation a.2.card) := by
    rw [check ⟨a.2.card,by omega⟩];exact zero _
  have cnt : wt i cost = a.1.card :=
    weight i rows flag a.1 (List.nodup_finRange _) (List.toFinset_finRange _) e.row
  have le : wt i total ≤ 5 := by
    unfold total wt
    exact List.countP_le_length.trans (by simp [colors])
  rw [violation,conj,conj,invert e.lt,invert e.lt,geSpec e.lt,cnt,disj,disj,conj,
    moreSpec e.lt _ _ _ le,moreSpec e.lt _ _ _ le,cnt,fullCount g e,invert e.lt] at no
  have h := unblocked g safe e
  have l : ¬ 4-a.2.card ≤ a.1.card := by omega
  simp only [h,l,not_false_eq_true,true_and,not_or,not_lt] at no
  refine ⟨by unfold weightOf; omega,?_,?_⟩
  · intro ex
    have less : a.1.card + a.2.card < (O a).card + ((table g).free a).card := ex
    have ok := not_not.mp (fun n => no.1.2 ⟨less,n⟩)
    simpa only [typeA,typeB,Kind,disj,conj,occSpec g e,missSpec g e,vacSpec g e,
      invert e.lt,e.row,and_assoc] using ok
  · intro w small
    have b := no.2
    have ce : a.2.card ≤ 1 := by unfold weightOf at w;omega
    simp only [guardBad,if_pos ce,conj,disj,fullSpec,e.lt,and_true,invert e.lt,
      geSpec e.lt,cnt,occSpec g e,vacSpec g e,horSpec g e] at b
    rw [← not_or]
    intro bad
    apply b
    refine ⟨⟨?_,?_⟩,bad⟩
    · unfold weightOf at w;omega
    · rcases small with z|t
      · left;left;unfold weightOf at z;omega
      · exact t.elim (fun r => .inl (.inr r)) Or.inr
end
end Relative.Four
