import Relative.HeavyMixed
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace Heavy
open Wheel
variable (p : Heavy F x) {D : Stock X (Finset X)}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem unique {v u : D.H} (b : p.leaf D v) (e : D.J.Adj v u) (a : ext D u)
    (t) (f : D.J.Adj v t) (g : ext D t) : u = t := by
  by_contra n
  have U := card_pos.mpr a
  have T := card_pos.mpr g
  have lim := b.2.1
  unfold w at lim
  have cut := Stock.cut m v {v,u,t} (by
    intro y s
    simp at s
    rcases s with rfl|rfl|rfl
    · exact self _ _
    · exact .inr e
    exact .inr f)
  simp [Stock.count,e.ne,f.ne,n] at cut
  omega



include m in
theorem small {v u : D.H} (b : p.leaf D v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (only : ∀ t, D.J.Adj u t → p.leaf D t → t = v) :
    p.hold D u = ∅ ∧ (p.need D v ∪ p.need D u).card ≤ 3 := by
  have z := card_pos.mpr a
  have one : (D.B u).card = 1 := by unfold w at l;omega
  have zero : D.A u = ∅ := card_eq_zero.mp (by unfold w at l;omega)
  have small (t) (h : w D t ≤ 2) : ¬ loaded D t := by
    intro c
    have p := card_pos.mpr c.2
    have q := c.1
    unfold w at h;omega
  refine ⟨by rw [hold,if_pos a,if_neg (small u (by omega)) ,zero];simp,?_⟩
  by_contra! hi
  have all : p.need D v ∪ p.need D u = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have either (k) : k ∈ p.need D v ∨ k ∈ p.need D u :=
    mem_union.mp (all.symm ▸ mem_univ k : k ∈ p.need D v ∪ p.need D u)
  have sub : p.need D v ⊆ whole F p.c D v := by
    intro k h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i f
    by_contra n
    rcases p.rescue m b.1 h f n with ⟨j,t,g,_⟩|w
    · have eq := p.unique m b e a _ t g.1
      subst j
      exact absurd (g.2.1.symm.trans l) (by decide)
    exact small v b.2.1.le w.1
  obtain ⟨lv,cv⟩ := Packets.entries p.h D v
  obtain ⟨lu,cu⟩ := Packets.entries p.h D u
  have rank := p.h.2.2.2 _ (union_subset lv lu) (by
    intro y _
    rcases either (p.c y) with g|g
    · obtain ⟨s,t,d⟩ := (mem_filter.mp (sub g)).2 y rfl
      exact ⟨s,mem_union_left _ t,d⟩
    by_cases h : horizontal F D u y
    · obtain ⟨s,t,d⟩ := h
      exact ⟨s,mem_union_right _ t,d⟩
    obtain ⟨j,d,o,t⟩ := (p.rescue m a g rfl h).resolve_right (fun f => small u (by omega) f.1)
    have w : y ∈ D.A v := only j d o ▸ t
    exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem F.1 w)),p.h.1 _⟩)
  have lim := rank.trans (card_union_le ..)
  rw [b.2.1] at cv
  omega

end Heavy
theorem Heavy.bound (p : Heavy F x) : (sys F p.h).Bound 4 := by
  by_contra no
  unfold System.Bound at no
  push Not at no
  obtain ⟨W,r,t⟩ := no
  obtain ⟨D,m⟩ := Stock.minimal (sys F p.h) 4 ⟨W,r,t⟩
  letI := D.fin
  let plan : Rule D.H :=
    { J := D.J
      R := D.R
      bad := p.leaf D
      ext := ext D
      keep := p.hold D
      base := fun v => if p.quiet D v then p.hold D v ∪ p.need D v else p.hold D v
      cost := w D
      paid := fun v => by
        split
        · exact ⟨subset_union_left,p.paid m (by assumption)⟩
        exact ⟨Subset.rfl,p.holdCost v⟩
      pos := fun v e => (card_pos.mpr e).trans_le (Nat.le_add_left ..)
      mixed := fun _ b => b.1
      unique := fun _ b _ e a => ⟨⟨b.2.1.ge,b.2.2⟩,p.unique m b e a⟩
      home := fun v off => by
        rw [if_pos (show p.quiet D v from off)]
        exact subset_union_right
      small := fun _ b _ e a => p.small m b e a }
  apply (not_lt_of_ge ?_) m.bad.2
  change _ ≤ (∑ v, (D.A v).card) + ∑ v, (D.B v).card
  rw [← sum_add_distrib]
  exact plan.project

end
end Relative.Packets
