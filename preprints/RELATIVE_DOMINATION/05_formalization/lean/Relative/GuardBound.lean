import Relative.GuardHome
namespace Relative.Packets
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {c : X → C} {D : Stock X (Finset X)}
variable (h : Valid F) (p : Pattern F c) (m : D.Minimal (sys F h) 4)

theorem entries (h : Valid F) (D : Stock X (Finset X)) (v : D.H) :
    localRows F D v ⊆ F.2 ∧ (localRows F D v).card ≤ w D v := by
  refine ⟨?_,(card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))⟩
  intro s a
  rcases mem_union.mp a with t|t
  · obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact h.2.2.1 i
  exact (mem_filter.mp t).2

include m p in
theorem small {v u : D.H} (b : bad F c D v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (only : ∀ t, D.J.Adj u t → bad F c D t → t = v) :
    keep F c D u = ∅ ∧ (needs F c D v ∪ needs F c D u).card ≤ 3 := by
  have B := card_pos.mpr a
  have zero : D.A u = ∅ := card_eq_zero.mp (by unfold w at l; omega)
  have good : ¬ bad F c D u := by
    intro t
    obtain ⟨x,q⟩ := (mixed h p m t).2
    simp [zero] at q
  refine ⟨by rw [keep,if_neg good,zero,image_empty],?_⟩
  obtain ⟨cost,_,uniq⟩ := twoSlots h p m b e a
  by_contra excess
  have all : needs F c D v ∪ needs F c D u = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨lv,cv⟩ := entries h D v
  obtain ⟨lu,cu⟩ := entries h D u
  have cover : Covers (localRows F D v ∪ localRows F D u) (fun _ => True) := by
    intro x _
    by_contra n
    have miss₁ : ¬ ∃ s ∈ localRows F D v, x ∈ s :=
      fun ⟨s,t,j⟩ => n ⟨s,mem_union_left _ t,j⟩
    have miss₂ : ¬ ∃ s ∈ localRows F D u, x ∈ s :=
      fun ⟨s,t,j⟩ => n ⟨s,mem_union_right _ t,j⟩
    rcases mem_union.mp (all.symm ▸ mem_univ (c x) :
        c x ∈ needs F c D v ∪ needs F c D u) with t|t
    · obtain ⟨y,f,z,_⟩ := send h m t x rfl miss₁
      exact good ((uniq y f (mixed h p m z).1).symm ▸ z)
    obtain ⟨y,f,z,q,_⟩ := send h m t x rfl miss₂
    have A : x ∈ D.A v := only y f z ▸ q
    exact miss₁ ⟨_,mem_union_left _ (mem_image_of_mem F.1 A),h.1 x⟩
  have q := (h.2.2.2 _ (union_subset lv lu) cover).trans (card_union_le ..)
  omega

include p in
theorem guarded : (sys F h).Bound 4 := by
  by_contra no
  unfold System.Bound at no
  push Not at no
  obtain ⟨W,r,t⟩ := no
  obtain ⟨D,m⟩ := Stock.minimal (sys F h) 4 ⟨W,r,t⟩
  letI := D.fin
  let plan : Rule D.H :=
    { J := D.J
      R := D.R
      bad := bad F c D
      ext := ext D
      keep := keep F c D
      base := base F c D
      cost := w D
      paid := paid h p D
      pos := fun v e => (card_pos.mpr e).trans_le (Nat.le_add_left ..)
      mixed := fun _ b => (mixed h p m b).1
      unique := fun _ b _ e a => by
        obtain ⟨i,j,k⟩ := twoSlots h p m b e a
        exact ⟨⟨i.ge,j⟩,k⟩
      home := fun _ off => home h p m off
      small := fun _ b _ e a => small h p m b e a }
  apply (not_lt_of_ge ?_) m.bad.2
  change _ ≤ (∑ v, (D.A v).card) + ∑ v, (D.B v).card
  rw [← sum_add_distrib]
  exact plan.project
end
end Relative.Packets
