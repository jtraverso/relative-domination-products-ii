import Relative.ShelterPure
namespace Relative.Packets.Shelter.Choice
open Finset Saturation Absorb Wheel Heavy
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X} {p : Shelter F x}
variable {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem rescue (a : ext D v) {k} (b : k ∈ P.need v) {y} (f : p.c y = k)
    (n : ¬ horizontal F D v y) :
    (∃ t, D.J.Adj v t ∧ P.leaf t ∧ y ∈ D.A t) ∨ P.near v := by
  obtain ⟨t,e,r,d⟩ := P.source m b f n
  have z := Stock.two m (D.J.symm e)
  have j := card_pos.mpr a
  have w2 := card_pos.mpr (show (D.A t).Nonempty from ⟨_,r⟩)
  have alt := ((P.lost m r d).2.resolve_left (fun l => by have := l.1;omega)).2.2.2
  rcases alt with h|⟨g,_⟩
  · exact .inr ⟨t,e,h⟩
  have w1 := card_pos.mpr g
  refine .inl ⟨t,e,⟨g,by unfold w;omega,?_⟩,r⟩
  apply eq_empty_of_forall_notMem
  intro l o
  obtain ⟨i,m',rfl⟩ := mem_image.mp (P.subHold g o)
  exact d (card_le_one.mp (show (D.A t).card ≤ 1 by omega) _ m' _ r ▸ o)

include m in
theorem noBoth (one : (D.B v).card = 1) (n : 2 ∈ P.need v) (z : 3 ∈ P.need v)
    (only : ∀ i ∈ D.A v, p.c i = 1) : False := by
  obtain ⟨s,e⟩ := card_eq_one.mp one
  have mX := (mem_filter.mp (P.wholeLow m z (by decide))).2 x ((p.atX x).mpr rfl)
  have hit := exteriorOnly mX (by
    intro i r u
    have iX : i = x := mem_singleton.mp (p.iso ▸ p.h.2.1 _ _ u)
    exact (by decide : (3 : C) ≠ 1) (((p.atX i).mpr iX).symm.trans (only _ r))) e
  have inside (y) (d : y = p.a ∨ y = p.b) (c : p.c y = 2) : y ∈ s := by
    have hor : horizontal F D v y := by
      by_contra miss
      obtain ⟨u,f,a,l⟩ := P.source m n c miss
      rcases (P.lost m a l).2 with g|g
      · have t := Stock.two m (D.J.symm f)
        have := g.1
        have := card_pos.mpr g.2
        omega
      exact d.elim g.2.1 g.2.2.1
    exact (exteriorOnly hor (fun i r h => (p.far y d).2 _ (only _ r) (p.h.2.1 _ _ h)) e).2
  exact p.apart s hit.1 hit.2 (inside _ (.inl rfl) p.pair.2.1) (inside _ (.inr rfl) p.pair.2.2)

include m in
theorem nearPaid (g : ext D v) (a : P.near v) :
    (P.hold v ∪ P.need v).card ≤ w D v := by
  have t := card_pos.mpr g
  have h := P.restrict a
  apply le_trans (card_le_card (union_subset_union (P.subHold g) (Subset.refl _)))
  by_cases r : (P.need v).card ≤ (D.B v).card
  · exact (card_union_le ..).trans (Nat.add_le_add card_image_le r)
  have b : (P.need v).card ≤ 2 := (card_le_card h).trans card_le_two
  have one : (D.B v).card = 1 := by omega
  have eq := eq_of_subset_of_card_le h (card_le_two.trans (by omega))
  have n : 2 ∈ P.need v := by rw [eq];decide
  have z : 3 ∈ P.need v := by rw [eq];decide
  by_cases h2 : 2 ∈ (D.A v).image p.c
  · have sub : (D.A v).image p.c ∪ P.need v ⊆ insert 3 ((D.A v).image p.c) := by
      rw [eq]
      exact union_subset (subset_insert ..) (insert_subset (mem_insert_of_mem h2)
        (singleton_subset_iff.mpr (mem_insert_self ..)))
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by rw [w,one];exact Nat.add_le_add card_image_le le_rfl))
  obtain ⟨u,e,l⟩ := a
  exfalso
  apply P.noBoth m one n z
  intro i w
  have n0 : p.c i ≠ 0 := fun f => (P.sub _ l).2.2.2 ⟨_,D.J.symm e,mem_image.mpr ⟨_,w,f⟩⟩
  have n3 : p.c i ≠ 3 := fun f => inactive (p:=p) m (P.targets n).1 ((p.atX i).mp f ▸ w)
  exact (show ∀ j : C, j ≠ 0 → j ≠ 2 → j ≠ 3 → j = 1 by decide) _ n0
    (fun f => h2 (mem_image.mpr ⟨_,w,f⟩)) n3

include m in
theorem unique (b : P.leaf v) (e : D.J.Adj v u) (a : ext D u)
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

end
end Relative.Packets.Shelter.Choice
