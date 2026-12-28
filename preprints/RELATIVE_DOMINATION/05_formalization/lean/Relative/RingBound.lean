import Relative.RingPair
namespace Relative.Packets.Wheel
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} (p : Wheel F x)
variable (D : Stock X (Finset X))

variable {D} (m : D.Minimal (sys F p.h.sat.1) 4)

include m in
theorem small {v u : D.H} (b : p.leaf D v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (only : ∀ t, D.J.Adj u t → p.leaf D t → t = v) :
    p.hold D u = ∅ ∧ (p.need D v ∪ p.need D u).card ≤ 3 := by
  have z := card_pos.mpr a
  have one : (D.B u).card = 1 := by unfold w at l;omega
  have zero : D.A u = ∅ := card_eq_zero.mp (by unfold w at l;omega)
  refine ⟨by simp [hold,if_pos a,zero],?_⟩
  by_contra! hi
  have all : p.need D v ∪ p.need D u = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have either (k) : k ∈ p.need D v ∨ k ∈ p.need D u :=
    mem_union.mp (all.symm ▸ mem_univ k : k ∈ p.need D v ∪ p.need D u)
  have disj : ∀ k : C, k = 0 ∨ k = 1 → k ∉ ({2,3} : Finset C) := by decide
  by_cases q : p.near D v
  · apply p.unitShort m b a l only
    intro k t
    exact (either k).resolve_left (fun g => disj k t (p.restrict q g))
  have sub := p.leafWhole m b e a l q
  by_cases r : p.near D u
  · have size := (card_le_card sub).trans (p.wholeCost D v)
    rw [b.2.1] at size
    have eq := (card_le_card (p.restrict r)).trans card_le_two
    have four := card_union_le (p.need D v) (p.need D u)
    have un := eq_of_subset_of_card_le (p.restrict r) (card_le_two.trans (by omega))
    have n : 2 ∈ p.need D u := by rw [un];decide
    have t : 3 ∈ p.need D u := by rw [un];decide
    have ab (y) (f : p.c y = 0 ∨ p.c y = 1) : horizontal F D v y := by
      have g := (either (p.c y)).resolve_right (fun k => disj _ f (p.restrict r k))
      exact (mem_filter.mp (sub g)).2 y rfl
    apply p.redLimit one (by simp [zero]) (p.requiredX m t) (p.requiredFive m n)
    by_contra miss
    rcases p.rescue m a n (p.atRow 7) miss with ⟨j,d,o,h⟩|⟨_,s⟩
    · exact p.sevenMissing b.2.1 ab (only _ d o ▸ h)
    exact absurd (p.inj s) (by decide)
  obtain ⟨lv,cv⟩ := Packets.entries p.h.sat.1 D v
  obtain ⟨lu,cu⟩ := Packets.entries p.h.sat.1 D u
  have rank := p.h.sat.1.2.2.2 _ (union_subset lv lu) (by
    intro y _
    rcases either (p.c y) with g|g
    · obtain ⟨s,t,d⟩ := (mem_filter.mp (sub g)).2 y rfl
      exact ⟨s,mem_union_left _ t,d⟩
    by_cases h : horizontal F D u y
    · obtain ⟨s,t,d⟩ := h
      exact ⟨s,mem_union_right _ t,d⟩
    obtain ⟨j,d,o,t⟩ := (p.rescue m a g rfl h).resolve_right (fun f => r f.1)
    have w : y ∈ D.A v := only j d o ▸ t
    exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem F.1 w)),p.h.sat.1.1 _⟩)
  have lim := rank.trans (card_union_le ..)
  rw [b.2.1] at cv
  omega

theorem bound : (sys F p.h.sat.1).Bound 4 := by
  by_contra no
  unfold System.Bound at no
  push Not at no
  obtain ⟨W,r,t⟩ := no
  obtain ⟨D,m⟩ := Stock.minimal (sys F p.h.sat.1) 4 ⟨W,r,t⟩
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
        exact ⟨Subset.rfl,p.holdCost D v⟩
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

theorem withPairs (h : Rim F x) (e : I ≃ outside x) (t : Bool)
    (eq : ShapeTree.entries F e = cycleMatrix t)
    (r : ∀ i : I, i = 2 ∨ i = 6 → ({x,(e i).val} : Finset X) ∈ F.2) :
    (sys F h.sat.1).Bound 4 := by
  apply bound (F := F) (x := x) ⟨h,e,t,eq,?_⟩
  intro i d
  apply blockFrom h e t eq i 5 i _ (r i d)
  unfold lowIndex
  rcases d with rfl|rfl <;> cases t <;> decide

end
end Relative.Packets.Wheel
