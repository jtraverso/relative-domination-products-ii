import Relative.ShelterMixed
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace Shelter.Choice
open Wheel
variable {p : Shelter F x} {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem small {v u : D.H} (b : P.leaf v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (only : ∀ t, D.J.Adj u t → P.leaf t → t = v) :
    P.hold u = ∅ ∧ (P.need v ∪ P.need u).card ≤ 3 := by
  have z := card_pos.mpr a
  have one : (D.B u).card = 1 := by unfold w at l;omega
  have zero : D.A u = ∅ := card_eq_zero.mp (by unfold w at l;omega)
  refine ⟨by rw [hold,if_neg (fun q => (P.sub _ q).2.1 a),zero];split <;> simp,?_⟩
  by_contra! hi
  have all : P.need v ∪ P.need u = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have either (k) : k ∈ P.need v ∨ k ∈ P.need u :=
    mem_union.mp (all.symm ▸ mem_univ k : k ∈ P.need v ∪ P.need u)
  have disj : ∀ k : C, k = 0 ∨ k = 1 → k ∉ ({2,3} : Finset C) := by decide
  by_cases q : P.near v
  · have lo (k : C) (t : k = 0 ∨ k = 1) : k ∈ whole F p.c D u := by
      apply P.wholeLow m ((either k).resolve_left (fun g => disj k t (P.restrict q g)))
      rcases t with rfl|rfl <;> decide
    have lim := wholeCost (p:=p) D u
    have sz := card_le_card (show ({0,1} : Finset C) ⊆ whole F p.c D u from
      insert_subset (lo _ (.inl rfl)) (singleton_subset_iff.mpr (lo _ (.inr rfl))))
    rw [show ({0,1} : Finset C).card = 2 by decide] at sz
    omega
  have sub : P.need v ⊆ whole F p.c D v := by
    intro k h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i f
    by_contra n
    rcases P.rescue m b.1 h f n with ⟨j,t,g,_⟩|w
    · have eq := P.unique m b e a _ t g.1
      subst j
      exact absurd (g.2.1.symm.trans l) (by decide)
    exact q w
  by_cases r : P.near u
  · have size := (card_le_card sub).trans (wholeCost (p:=p) D v)
    rw [b.2.1] at size
    have eq := (card_le_card (P.restrict r)).trans card_le_two
    have four := card_union_le (P.need v) (P.need u)
    have un := eq_of_subset_of_card_le (P.restrict r) (card_le_two.trans (by omega))
    have n : 2 ∈ P.need u := by rw [un];decide
    have t : 3 ∈ P.need u := by rw [un];decide
    exact P.noBoth m one n t (by simp [zero])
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
    obtain ⟨j,d,o,t⟩ := (P.rescue m a g rfl h).resolve_right r
    have w : y ∈ D.A v := only j d o ▸ t
    exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem F.1 w)),p.h.1 _⟩)
  have lim := rank.trans (card_union_le ..)
  rw [b.2.1] at cv
  omega

end Shelter.Choice
theorem Shelter.bound (p : Shelter F x) : (sys F p.h).Bound 4 := by
  by_contra no
  unfold System.Bound at no
  push Not at no
  obtain ⟨W,r,t⟩ := no
  obtain ⟨D,m⟩ := Stock.minimal (sys F p.h) 4 ⟨W,r,t⟩
  letI := D.fin
  obtain ⟨P⟩ := p.choose D
  let plan : Rule D.H :=
    { J := D.J
      R := D.R
      bad := P.leaf
      ext := ext D
      keep := P.hold
      base := fun v => if P.quiet v then P.hold v ∪ P.need v else P.hold v
      cost := w D
      paid := fun v => by
        split
        · exact ⟨subset_union_left,P.paid m (by assumption)⟩
        exact ⟨Subset.rfl,P.holdCost v⟩
      pos := fun v e => (card_pos.mpr e).trans_le (Nat.le_add_left ..)
      mixed := fun _ b => b.1
      unique := fun _ b _ e a => ⟨⟨b.2.1.ge,b.2.2⟩,P.unique m b e a⟩
      home := fun v off => by
        rw [if_pos (show P.quiet v from off)]
        exact subset_union_right
      small := fun _ b _ e a => P.small m b e a }
  apply (not_lt_of_ge ?_) m.bad.2
  change _ ≤ (∑ v, (D.A v).card) + ∑ v, (D.B v).card
  rw [← sum_add_distrib]
  exact plan.project

end
end Relative.Packets
