import Relative.TwinCost
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace Twin
open Wheel
variable (p : Twin F x) {D : Stock X (Finset X)}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem small {v u : D.H} (b : p.leaf D v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (only : ∀ t, D.J.Adj u t → p.leaf D t → t = v) :
    p.hold D u = ∅ ∧ (p.need D v ∪ p.need D u).card ≤ 3 := by
  have z := card_pos.mpr a
  have one : (D.B u).card = 1 := by unfold w at l;omega
  have zero : D.A u = ∅ := card_eq_zero.mp (by unfold w at l;omega)
  refine ⟨by rw [hold,if_neg (fun q => q.2.1 a),zero];split <;> simp,?_⟩
  by_contra! hi
  have all : p.need D v ∪ p.need D u = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have either (k) : k ∈ p.need D v ∨ k ∈ p.need D u :=
    mem_union.mp (all.symm ▸ mem_univ k : k ∈ p.need D v ∪ p.need D u)
  have disj : ∀ k : C, k = 0 ∨ k = 1 → k ∉ ({2,3} : Finset C) := by decide
  by_cases q : p.near D v
  · have lo (k : C) (t : k = 0 ∨ k = 1) : k ∈ whole F p.c D u := by
      apply p.wholeLow m ((either k).resolve_left (fun g => disj k t (p.restrict q g)))
      rcases t with rfl|rfl <;> decide
    have lim := p.wholeCost D u
    have sz := card_le_card (show ({0,1} : Finset C) ⊆ whole F p.c D u from
      insert_subset (lo _ (.inl rfl)) (singleton_subset_iff.mpr (lo _ (.inr rfl))))
    rw [show ({0,1} : Finset C).card = 2 by decide] at sz
    omega
  have sub : p.need D v ⊆ whole F p.c D v := by
    intro k h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i f
    by_contra n
    rcases p.rescue m b.1 h f n with ⟨j,t,g,_⟩|w
    · have eq := p.unique m b e a _ t g.1
      subst j
      exact absurd (g.2.1.symm.trans l) (by decide)
    exact q w.1
  by_cases r : p.near D u
  · have size := (card_le_card sub).trans (p.wholeCost D v)
    rw [b.2.1] at size
    have eq := (card_le_card (p.restrict r)).trans card_le_two
    have four := card_union_le (p.need D v) (p.need D u)
    have un := eq_of_subset_of_card_le (p.restrict r) (card_le_two.trans (by omega))
    have n : 2 ∈ p.need D u := by rw [un];decide
    have t : 3 ∈ p.need D u := by rw [un];decide
    obtain ⟨s,h⟩ := card_eq_one.mp one
    have X0 := exteriorOnly ((mem_filter.mp (p.wholeLow m t (by decide))).2 x
      ((p.atX x).mpr rfl)) (by simp [zero]) h
    have ap := p.apart s X0.1 X0.2
    have donor (y) (d : y = p.a ∨ y = p.b) (o : y ∉ s) : y ∈ D.A v := by
      have miss : ¬ horizontal F D u y := fun f =>
        o (exteriorOnly f (by simp [zero]) h).2
      rcases p.rescue m a n (p.high _ d) miss with ⟨j,t,g,f⟩|⟨_,na,nb,_⟩
      · exact only j t g ▸ f
      exact (d.elim na nb).elim
    have lim := b.2.1
    have pos := card_pos.mpr b.1
    exact p.ne (card_le_one.mp (show (D.A v).card ≤ 1 by unfold w at lim;omega)
      _ (donor _ (.inl rfl) ap.1) _ (donor _ (.inr rfl) ap.2))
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
    obtain ⟨j,d,o,t⟩ := (p.rescue m a g rfl h).resolve_right (fun f => r f.1)
    have w : y ∈ D.A v := only j d o ▸ t
    exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem F.1 w)),p.h.1 _⟩)
  have lim := rank.trans (card_union_le ..)
  rw [b.2.1] at cv
  omega

end Twin
theorem Twin.bound (p : Twin F x) : (sys F p.h).Bound 4 := by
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
