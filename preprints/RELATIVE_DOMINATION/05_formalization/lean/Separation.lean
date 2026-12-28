import Optimized
namespace Relative.Four
open Finset
open scoped Classical
noncomputable section
variable {Y : Type} (g : Y → X → Prop)

def traces : Finset (Finset X) := univ.filter (fun t => ∃ j, t = univ.filter (g j))

theorem member {s} (m : s ∈ traces g) : ∃ j, s = univ.filter (g j) := (mem_filter.mp m).2

def BothLeaks := (∃ j, g j 3 ∧ g j 4 ∧ g j 5) ∧
  (∃ j, g j 2 ∧ g j 3 ∧ g j 4 ∧ g j 7)

theorem splitsTwin (r : Rank g) (i j : X) (d : i ≠ j) (h : j ≠ 8)
    (twin : ∀ a ∈ real, a.testBit j.val = true → a.testBit i.val = true)
    (bad : ¬ Critical g i) : ∃ a, g a j ∧ ¬ g a i := by
  unfold Critical Lower at bad
  push Not at bad
  obtain ⟨E,l,sub,lt,c⟩ := bad
  obtain ⟨x,no,miss⟩ := r E (256::l) (by
    intro a b
    rcases List.mem_cons.mp b with rfl|b
    · decide
    exact sub _ b) (by simp;omega)
  have off : x ≠ 8 := by
    rintro rfl
    exact miss ⟨256,List.mem_cons_self,by decide⟩
  have eq : x = i := by
    by_contra n
    obtain ⟨a,m,u⟩ := c x ⟨off,n⟩ (by simpa using no)
    exact miss ⟨_,List.mem_cons_of_mem _ m,u⟩
  subst x
  by_cases yes : ∃ a ∈ E, g a j
  · obtain ⟨a,m,f⟩ := yes
    exact ⟨_,f,fun b => no ⟨a,m,b⟩⟩
  obtain ⟨a,m,u⟩ := c j ⟨h,d.symm⟩ (by simpa using yes)
  exact (miss ⟨_,List.mem_cons_of_mem _ m,twin a (sub a m) u⟩).elim

/-- With both forbidden traces present, the two twin tests alone force
four different exterior profiles. Multiplicity is irrelevant. -/
theorem fourRequired (r : Rank g) (both : BothLeaks g)
    (l : ¬ Critical g 3) (u : ¬ Critical g 4) : 4 ≤ (traces g).card := by
  obtain ⟨⟨a,a3,a4,a5⟩,⟨b,b2,b3,b4,b7⟩⟩ := both
  obtain ⟨c,c4,c3⟩ := splitsTwin g r 3 4 (by decide) (by decide) (by decide +kernel) l
  obtain ⟨d,d3,d4⟩ := splitsTwin g r 4 3 (by decide) (by decide) (by decide +kernel) u
  let t (y : Y) := univ.filter (g y)
  have mem (y) : t y ∈ traces g := mem_filter.mpr ⟨mem_univ _,y,rfl⟩
  have neq (y z i) (f : g y i) (n : ¬ g z i) : t y ≠ t z := by
    intro e
    have m : i ∈ t z := e ▸ (show i ∈ t y from mem_filter.mpr ⟨mem_univ _,f⟩)
    exact n (mem_filter.mp m).2
  have nb : ¬ g b 5 := by
    intro b5
    obtain ⟨x,no,miss⟩ := r {b} [71,256] (by decide) (by simp)
    have options : ∀ y : X, ¬ (∃ w ∈ ([71,256] : List ℕ), w.testBit y.val = true) →
        y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 7 := by decide +kernel
    rcases options _ miss with rfl|rfl|rfl|rfl
    · exact no ⟨_,mem_singleton_self _,b3⟩
    · exact no ⟨_,mem_singleton_self _,b4⟩
    · exact no ⟨_,mem_singleton_self _,b5⟩
    exact no ⟨_,mem_singleton_self _,b7⟩
  have count : ({t a,t b,t c,t d} : Finset (Finset X)).card = 4 := by
    simp [neq _ _ _ a5 nb,neq _ _ _ a3 c3,neq _ _ _ a4 d4,neq _ _ _ b3 c3,
      neq _ _ _ b4 d4,neq _ _ _ c4 d4]
  exact count.ge.trans (card_le_card (insert_subset (mem a) (insert_subset (mem b)
    (insert_subset (mem c) (singleton_subset_iff.mpr (mem d))))))

def example4 (i : Fin 4) (x : X) : Prop :=
  ([23,57,156,202] : List ℕ)[i.val]!.testBit x.val = true

def witness (i : X) : Finset (Fin 4) × List ℕ :=
  if i = 2 then ({1,3},[]) else if i = 3 then ({0},[228]) else if i = 4 then ({3},[39])
  else if i = 5 then ({2},[71]) else if i = 6 then ({2},[39]) else ({1},[71])

set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

theorem works : (sys example4).Bound 4 := by
  apply (System.nineCriterion (sys example4) (by
    change ∀ i j : X, (base i).testBit j.val = true → (base j).testBit i.val = true
    decide +kernel)).mpr
  have small : ∀ A : Finset X, ∀ B : Finset (Fin 4), A.card + B.card < 4 →
      ∃ x : X, ¬ (∃ i ∈ A, (base i).testBit x.val = true) ∧ ¬ (∃ j ∈ B, example4 j x) := by
    unfold example4
    decide +kernel
  intro A B cov
  by_contra! lt
  obtain ⟨x,h,k⟩ := small A B lt
  exact (cov x).elim h k

theorem sharpLeaks : Rank example4 ∧ BothLeaks example4 ∧
    (∀ i : X, 2 ≤ i.val → i.val < 8 → ¬ Critical example4 i) ∧
    (traces example4).card = 4 := by
  have rank := (rankIff _).mp works
  have both : BothLeaks example4 := by unfold BothLeaks example4;decide +kernel
  have fail (i : X) (l : 2 ≤ i.val) (u : i.val < 8) : ¬ Critical example4 i := by
    have test : ∀ j : X, 2 ≤ j.val → j.val < 8 →
        (∀ a ∈ (witness j).2, a ∈ real) ∧ (witness j).1.card + (witness j).2.length < 3 ∧
        ∀ x : X, x ≠ 8 ∧ x ≠ j →
          (∃ k ∈ (witness j).1, example4 k x) ∨ (∃ a ∈ (witness j).2, a.testBit x.val = true) := by
      unfold example4
      decide +kernel
    obtain ⟨m,b,c⟩ := test i l u
    intro crit
    obtain ⟨x,r,h,k⟩ := crit _ _ m b
    exact (c x r).elim h k
  refine ⟨rank,both,fail,le_antisymm ?_ (fourRequired _ rank both
    (fail 3 (by decide) (by decide)) (fail 4 (by decide) (by decide)))⟩
  have sub : traces example4 ⊆ univ.image (fun i => univ.filter (example4 i)) := by
    intro s m
    obtain ⟨i,h⟩ := member _ m
    exact mem_image.mpr ⟨i,mem_univ _,h.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp))
end
end Relative.Four
