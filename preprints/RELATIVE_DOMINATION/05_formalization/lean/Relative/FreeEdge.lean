import Relative.FreeFill
namespace Relative.FreeFive
open Finset
open scoped Classical
noncomputable section
variable {Y : Type} {g : Y → X → Prop} {a b : Node Y}

theorem present {x : X} (h : x ∈ a.1) : col x ∈ O a := mem_image_of_mem col h

theorem forbidden (v : (table g).valid a) : 9 ∉ a.1 ∧ 10 ∉ a.1 :=
  ⟨fun m => (by have := low g v _ m; exact (by decide : ¬(9:X).val < 9) this),
   fun m => (by have := low g v _ m; exact (by decide : ¬(10:X).val < 9) this)⟩

theorem tightCases (k : Kind g a) (w : weightOf a = 3) (e : a.2.card = 1) :
    (a.1 = {7,0} ∧ 1 ∈ (table g).free a) ∨
    (a.1 = {8,1} ∧ 2 ∈ (table g).free a) ∨
    (a.1 = {8,0} ∧ 1 ∈ (table g).free a) ∨
    (a.1 = {8,5} ∧ 0 ∈ (table g).free a) := by
  have eq (x y : X) (hx : x ∈ a.1) (hy : y ∈ a.1) (d : x ≠ y) : a.1 = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    unfold weightOf at w
    rw [card_insert_of_notMem (by simpa using d),card_singleton]
    omega
  rcases k.2.2.2 w e with ⟨p,q,t⟩|⟨p,q,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · exact .inl ⟨eq _ _ p q (by decide),t⟩
  · exact .inr (.inl ⟨eq _ _ p q (by decide),t⟩)
  · exact .inr (.inr (.inl ⟨eq _ _ p q (by decide),t⟩))
  · exact .inr (.inr (.inr ⟨eq _ _ p q (by decide),t⟩))

theorem choice (k : Kind g a) (n : Finset C) (ad : (table g).admissible a n) :
    pick a n ∈ O a ∧ pick a n ∈ n := by
  unfold pick
  split
  next p =>
    refine ⟨?_,p.2⟩
    rcases tightCases k p.1.1 p.1.2.1 with ⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩
    · exact present (show (0:X) ∈ a.1 by rw [u];decide)
    · exact present (show (1:X) ∈ a.1 by rw [u];decide)
    · exact present (show (0:X) ∈ a.1 by rw [u];decide)
    · have bad := p.1.2.2
      rw [u] at bad
      exact False.elim ((by decide : ¬ ((7:X) ∈ ({8,5} : Finset X) ∨ (1:X) ∈ ({8,5} : Finset X))) bad)
  rcases k.2.2.1 with ⟨h,z,_⟩|⟨h,z,d⟩
  · rw [if_pos h]
    exact ⟨present h,ad.1 z⟩
  have no : 7 ∉ a.1 := fun m => (mem_sdiff.mp d).2
    (mem_union_left _ (show (3:C) ∈ O a from present m))
  rw [if_neg no]
  exact ⟨present h,ad.1 z⟩

theorem useful (k : Kind g a) (w : weightOf a = 3) (e : a.2.card = 1) :
    (0 ∈ (table g).free a) ∨
    (0 ∈ O a ∧ a.1 ⊆ {0,1,7,8} ∧ ∀ x ∈ ({0,1,7,8} : Finset X), (table g).hor a x) := by
  rcases tightCases k w e with ⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨_,m⟩
  all_goals try exact Or.inl m
  all_goals
    right
    refine ⟨by unfold O; rw [u]; decide,by rw [u]; decide,?_⟩
    have cover : ∀ x ∈ ({0,1,7,8} : Finset X), ∃ j ∈ a.1, (base j).testBit x.val = true := by
      rw [u]; decide +kernel
    exact fun x t => .inl (cover x t)

theorem pair (ka : Kind g a) (kb : Kind g b) (adj : (table g).compat a b)
    (ab : ∀ c ∈ O a, c ∉ (table g).free b)
    (ba : ∀ c ∈ O b, c ∉ (table g).free a) :
    1 < ((table g).free a ∩ (table g).free b).card := by
  obtain ⟨u,v,_,_,service⟩ := adj
  change weightOf a + b.2.card < 5 at u
  change weightOf b + a.2.card < 5 at v
  have h := ka.1
  have i := kb.1
  have p := ka.2.1
  have q := kb.2.1
  have both : (0:C) ∈ (table g).free a ∩ (table g).free b := by
    rcases useful ka (by omega) (by omega) with x|⟨x,m,l⟩ <;>
      rcases useful kb (by omega) (by omega) with y|⟨y,n,j⟩
    · exact mem_inter.mpr ⟨x,y⟩
    · exact (ba _ y x).elim
    · exact (ab _ x y).elim
    · rcases service with ⟨z,r,t⟩|⟨z,r,t⟩
      · exact (t (l z (n r))).elim
      exact (t (j z (m r))).elim
  rcases ka.2.2.1 with ⟨x,_,d⟩|⟨x,_,d⟩ <;> rcases kb.2.2.1 with ⟨_,_,f⟩|⟨_,_,f⟩
  · exact one_lt_card.mpr ⟨_,both,4,mem_inter.mpr ⟨d,f⟩,by decide⟩
  · exact (ab 3 (present x) f).elim
  · exact (ab 4 (present x) f).elim
  exact one_lt_card.mpr ⟨_,both,3,mem_inter.mpr ⟨d,f⟩,by decide⟩
end
end Relative.FreeFive
