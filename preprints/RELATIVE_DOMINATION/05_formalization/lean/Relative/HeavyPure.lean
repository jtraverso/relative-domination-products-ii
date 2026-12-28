import Relative.Heavy
namespace Relative.Packets.Heavy
open Finset Saturation Absorb Wheel
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X} (p : Heavy F x)
variable {D : Stock X (Finset X)} {v u : D.H} (m : D.Minimal (sys F p.h) 4)

include m in
theorem purePaid (z : ¬ ext D v) : (p.hold D v ∪ p.need D v).card ≤ w D v := by
  by_cases r : v ∈ D.R
  swap
  · exact (card_le_card (union_subset Subset.rfl (fun _ b => (r (p.targets b).1).elim))).trans
      (p.holdCost v)
  have off := p.inactive m r
  have no : 3 ∉ p.need D v := by
    intro d
    obtain ⟨i,a,t⟩ := emptyRow z (p.service m d p.hi (.inr rfl))
    exact off ((mem_singleton.mp (show i ∈ ({x} : Finset X) from p.iso ▸ p.h.2.1 _ _ t)) ▸ a)
  have lowHeld (k) (b : k ∈ p.need D v) (l : low k) : k ∈ (D.A v).image p.c := by
    obtain ⟨e,q⟩ := p.privateLow k l
    obtain ⟨i,a,t⟩ := emptyRow z (p.service m b e (.inl l))
    exact mem_image.mpr ⟨_,a,(q i (p.h.2.1 _ _ t)).trans e⟩
  by_cases c : p.changeAt D v
  · obtain ⟨_,i,h⟩ := p.changed m c
    have sub : p.need D v ⊆ p.hold D v := by
      intro k b
      rw [h,mem_singleton]
      have f : k ≠ 3 := fun t => no (t ▸ b)
      by_contra n
      have l := (show ∀ j : C, j ≠ 3 → j ≠ 2 → low j by unfold low;decide) _ f n
      exact f (mem_singleton.mp (i ▸ lowHeld k b l : k ∈ ({3} : Finset C)))
    rw [union_eq_left.mpr sub]
    exact p.holdCost v
  rw [hold,if_neg z,if_neg c]
  have E := not_nonempty_iff_eq_empty.mp (show ¬ (D.B v).Nonempty from z)
  rw [w,E,card_empty,add_zero]
  by_cases big : (D.A v).card = 3
  · rw [if_pos ⟨r,big⟩]
    have b := card_le_card (show ((D.A v).image p.c).erase 3 ∪ p.need D v ⊆ univ.erase 3 from
      fun k h => mem_erase.mpr ⟨by
        rintro rfl
        exact (mem_union.mp h).elim (notMem_erase _ _) no,mem_univ _⟩)
    exact b.trans (by rw [big];decide)
  rw [if_neg (fun h => big h.2)]
  have lim := Stock.one m v
  have price := p.price _ (show (D.A v).card ≤ 2 by omega) off
  apply le_trans (card_le_card (union_subset subset_union_left ?_)) price
  intro k b
  by_cases l : low k
  · exact mem_union_left _ (lowHeld k b l)
  have eq := (show ∀ i : C, ¬ low i → i ≠ 3 → i = 2 by unfold low;decide) k l (fun t => no (t ▸ b))
  subst k
  by_cases l : 2 ∈ (D.A v).image p.c
  · exact mem_union_left _ l
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y t
  by_cases f : horizontal F D v y
  · obtain ⟨i,a,g⟩ := emptyRow z f
    exact ⟨_,mem_image_of_mem _ a,g⟩
  obtain ⟨u,e,a,d⟩ := p.source m b t f
  have load := ((p.drop m a d).2.1.resolve_left (by rw [t];decide)).2
  obtain ⟨_,_,few,unique⟩ := p.nextTo m e load
  have only (j) (g : j ∈ D.A v) : low (p.c j) := by
    have n : p.c j ≠ 2 := fun h => l (mem_image.mpr ⟨_,g,h⟩)
    have v' : p.c j ≠ 3 := fun h => c ⟨r,⟨u,e,load⟩,mem_image.mpr ⟨_,g,h⟩⟩
    exact (show ∀ i : C, i ≠ 2 → i ≠ 3 → low i by unfold low;decide) _ n v'
  have donor (i) (g : p.c i = 2) : i ∈ D.A u := by
    have miss : ¬ horizontal F D v i := by
      intro h
      obtain ⟨j,w,h'⟩ := emptyRow z h
      exact p.separate i g j (only _ w) (p.h.2.1 _ _ h')
    obtain ⟨j,h,w,d⟩ := p.source m b g miss
    have m' := ((p.drop m w d).2.1.resolve_left (by rw [g];decide)).2
    exact unique j h (card_pos.mp (by have := m'.1;omega)) (.inr m') ▸ w
  exact (p.pair.1 (card_le_one.mp few _ (donor _ p.pair.2.1) _ (donor _ p.pair.2.2))).elim

include m in
theorem rescue (a : ext D v) {k} (b : k ∈ p.need D v) {y} (f : p.c y = k)
    (n : ¬ horizontal F D v y) :
    (∃ t, D.J.Adj v t ∧ p.leaf D t ∧ y ∈ D.A t) ∨
      (loaded D v ∧ 2 ∉ p.need D v) := by
  obtain ⟨t,e,g,l⟩ := p.source m b f n
  have q := Stock.two m (D.J.symm e)
  have j := card_pos.mpr a
  rcases (p.drop m g l).2.2 with r|r|r
  · have m1 := card_pos.mpr r
    have m2 := card_pos.mpr (show (D.A t).Nonempty from ⟨_,g⟩)
    refine .inl ⟨t,e,⟨r,by unfold w;omega,?_⟩,g⟩
    have nl : ¬ loaded D t := fun w => by have := w.1;omega
    rw [hold,if_pos r,if_neg nl] at l ⊢
    apply eq_empty_of_forall_notMem
    intro k h
    obtain ⟨i,d,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    exact l (card_le_one.mp (show (D.A t).card ≤ 1 by omega) _ d _ g ▸ h)
  · obtain ⟨u,z,t'⟩ := r.2.1
    have eq := (p.nextTo m z t').2.2.2 _ (D.J.symm e) a (.inl ⟨_,g⟩)
    subst u
    refine .inr ⟨t',fun w => (p.targets w).2 _ e ?_⟩
    rw [(p.changed m r).2.2];simp
  omega
end
end Relative.Packets.Heavy
