import Relative.GuardCost
namespace Relative.Packets
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {c : X → C} {D : Stock X (Finset X)}
variable (h : Valid F) (p : Pattern F c) (m : D.Minimal (sys F h) 4)

include p m in
theorem twoSlots {v u : D.H} (b : bad F c D v) (e : D.J.Adj v u) (a : ext D u) :
    w D v = 2 ∧ keep F c D v = ∅ ∧ ∀ t, D.J.Adj v t → ext D t → u = t := by
  obtain ⟨d,r⟩ := mixed h p m b
  have A := card_pos.mpr r
  have B := card_pos.mpr d
  have U := card_pos.mpr a
  have lim := Stock.two m e
  refine ⟨by unfold w; omega,?_,?_⟩
  · rw [keep,if_pos b]
    by_contra n
    have sub : (D.A v).image c ⊆ stable F c D v := by
      have l : stable F c D v ⊆ (D.A v).image c :=
        image_mono c (filter_subset ..)
      have i : 0 < (stable F c D v).card := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
      have j := card_image_le (f := c) (s := D.A v)
      rw [eq_of_subset_of_card_le l (by omega)]
    apply (not_lt_of_ge (le_trans (card_le_card ?_) (protectedCost h p D v))) b
    unfold bill
    split
    · exact union_subset_union sub Subset.rfl
    exact sub.trans subset_union_left
  · intro t f g
    by_contra n
    have T := card_pos.mpr g
    have cut := Stock.cut m v {v,u,t} (by
      intro y s
      simp at s
      rcases s with rfl|rfl|rfl
      · exact self _ _
      · exact .inr e
      exact .inr f)
    simp [Stock.count,e.ne,f.ne,n] at cut
    omega

def needs (F : Frame X) (c : X → C) (D : Stock X (Finset X)) :=
  @wants D.H D.fin D.J D.R (keep F c D)

include m in
theorem send {v : D.H} {k : C} (t : k ∈ needs F c D v) (x : X) (a : c x = k)
    (n : ¬ ∃ s ∈ localRows F D v, x ∈ s) :
    ∃ u, D.J.Adj v u ∧ bad F c D u ∧ x ∈ D.A u ∧ ¬ safe F c x := by
  letI := D.fin
  obtain ⟨r,l⟩ := (mem_filter.mp t).2
  rcases m.bad.1 v r x with ⟨i,b,f⟩|⟨s,b,f⟩|⟨u,e,b⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem F.1 b),f⟩).elim
  · exact (n ⟨_,mem_union_right _ (mem_filter.mpr ⟨b,f.1⟩),f.2⟩).elim
  have z := l u e
  unfold keep at z
  split at z
  · rename_i d
    exact ⟨u,e,d,b,fun y => z (mem_image.mpr ⟨x,mem_filter.mpr ⟨b,y⟩,a⟩)⟩
  exact (z (mem_image.mpr ⟨x,b,a⟩)).elim

include m p in
theorem home {v : D.H} (off : ∀ u, D.J.Adj v u →
    ¬ (bad F c D v ∧ ext D u) ∧ ¬ (bad F c D u ∧ ext D v)) :
    needs F c D v ⊆ base F c D v := by
  intro k t
  letI := D.fin
  have r := (mem_filter.mp t).2.1
  by_cases a : k ∈ whole F c D v
  · unfold base
    split
    · exact mem_union_right _ a
    rw [bill,if_pos r]
    exact mem_union_right _ a
  have no : ¬ Serves (localRows F D v) k c :=
    fun z => a (mem_filter.mpr ⟨mem_univ _,z⟩)
  unfold Serves at no
  push Not at no
  obtain ⟨x,y,z⟩ := no
  obtain ⟨u,e,b,_,n⟩ := send h m t x y (fun ⟨s,l,i⟩ => z s l i)
  have pure : ¬ ext D v := fun g => (off u e).2 ⟨b,g⟩
  have good : ¬ bad F c D v := fun g => pure (mixed h p m g).1
  rw [base,if_neg good,bill,if_pos r]
  rcases p.guard k with ⟨i,o,d⟩|g
  · apply mem_union_left
    by_contra q
    have miss : ¬ ∃ s ∈ localRows F D v, i ∈ s := by
      rintro ⟨s,l,j⟩
      rcases mem_union.mp l with f|f
      · obtain ⟨a,w,rfl⟩ := mem_image.mp f
        exact q (mem_image.mpr ⟨a,w,(d a (h.2.1 a i j)).trans o⟩)
      exact pure ⟨s,(mem_filter.mp f).1⟩
    obtain ⟨_,_,_,_,s⟩ := send h m t i o miss
    exact s (.inl d)
  exact (n (.inr (by rw [y]; exact g x y))).elim
end
end Relative.Packets
