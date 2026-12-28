import Relative.ShelterNear
namespace Relative.Packets.Shelter.Choice
open Finset Saturation Absorb Wheel Heavy
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X} {p : Shelter F x}
variable {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem oneExt (b : (D.B v).card = 1) (i : X) (sel : i ∈ D.A v) (c : p.c i = 2)
    (R : Finset C) (serve : ∀ k ∈ R, low k → ∀ y, p.c y = k → horizontal F D v y)
    (hi : 3 ∈ R → horizontal F D v x)
    (alt : i = p.a ∨ i = p.b ∨ (0 ∈ R → 0 ∈ (D.A v).image p.c)) : R.card ≤ w D v := by
  obtain ⟨s,e⟩ := card_eq_one.mp b
  have g := card_pos.mp (show 0 < (D.B v).card by omega)
  have off := inactive (p:=p) m (Stock.replace m v (D.B v) Subset.rfl g ∅ (by simp)).1
  have pos := card_pos.mpr (show (D.A v).Nonempty from ⟨i,sel⟩)
  have cap := Stock.one m v
  unfold w
  by_cases d : 3 ∈ R
  · have t := exteriorOnly (hi d) (by
      intro j a w
      exact off (mem_singleton.mp (p.iso ▸ p.h.2.1 _ _ w) ▸ a)) e

    let tag (j) : C := if p.c j = 1 then 1 else 0
    have real (y) (k) (r : k ∈ R) (l : low k) (h : p.c y = k) (o : y ∉ s) :
        ∃ j ∈ D.A v, y ∈ F.1 j := by
      by_contra! no
      exact o (exteriorOnly (serve _ r l _ h) no e).2
    have pick (k) (r : k ∈ R) (l : low k) : ∃ j ∈ (D.A v).erase i, tag j = k := by
      rcases l with rfl|rfl
      · rcases or_assoc.symm.mp alt with f|f
        · obtain ⟨j,a,h⟩ := real _ _ r (.inl rfl) p.marks.1 (p.ban _ t.1 t.2).1
          have ne : j ≠ i := fun eq => (p.far _ f).1 (eq ▸ h)
          have n : p.c j ≠ 1 := by
            intro w
            have hit := p.guard j (.inr w) p.right (p.marks.2.trans w.symm)
            exact (p.only _ hit).2 h
          exact ⟨j,mem_erase.mpr ⟨ne,a⟩,if_neg n⟩
        obtain ⟨j,a,h⟩ := mem_image.mp (f r)
        have ne : j ≠ i := fun eq => (by decide : (2 : C) ≠ 0) (c.symm.trans (eq ▸ h))
        exact ⟨j,mem_erase.mpr ⟨ne,a⟩,if_neg (by rw [h];decide)⟩
      obtain ⟨j,a,h⟩ := real _ _ r (.inr rfl) p.marks.2 (p.ban _ t.1 t.2).2
      have ne : j ≠ i := fun eq => (by decide : (2 : C) ≠ 1) (c.symm.trans (p.only i (eq ▸ h)).1)
      exact ⟨j,mem_erase.mpr ⟨ne,a⟩,if_pos (p.only _ h).1⟩
    have sub : R ⊆ ((D.A v).erase i).image tag ∪ {2,3} := by
      intro k r
      by_cases h : low k
      · exact mem_union_left _ (mem_image.mpr (pick k r h))
      exact mem_union_right _ ((show ∀ k : C, ¬ low k → k ∈ ({2,3} : Finset C) by unfold low;decide) _ h)
    have q := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_le_two))
    rw [card_erase_of_mem sel] at q
    omega
  by_cases l : (D.A v).card = 1
  swap
  · have := atMost d;omega
  have missing : 0 ∉ R ∨ 1 ∉ R := by
    by_contra! f

    have firm : i = p.a ∨ i = p.b := by
      refine (or_assoc.symm.mp alt).resolve_right ?_
      intro h
      obtain ⟨j,a,r⟩ := mem_image.mp (h f.1)
      rw [card_le_one.mp l.le _ a _ sel,c] at r
      exact (by decide : (2 : C) ≠ 0) r
    have left := exteriorOnly (serve _ f.1 (.inl rfl) _ p.marks.1) (by
      intro j a
      rw [card_le_one.mp l.le _ a _ sel]
      exact (p.far _ firm).1) e
    apply p.block _ left.1 left.2
    intro y h
    exact (exteriorOnly (serve _ f.2 (.inr rfl) _ h) (by
      intro j a
      rw [card_le_one.mp l.le _ a _ sel]
      exact (p.far _ firm).2 _ h) e).2
  rcases missing with n|n
  · have sub : R ⊆ {1,2} := fun k r =>
      (show ∀ k : C, k ≠ 0 → k ≠ 3 → k ∈ ({1,2} : Finset C) by decide) k
        (fun e => n (e ▸ r)) (fun e => d (e ▸ r))
    exact (card_le_card sub).trans (card_le_two.trans (by omega))
  have sub : R ⊆ {0,2} := fun k r =>
    (show ∀ k : C, k ≠ 1 → k ≠ 3 → k ∈ ({0,2} : Finset C) by decide) k
      (fun e => n (e ▸ r)) (fun e => d (e ▸ r))
  exact (card_le_card sub).trans (card_le_two.trans (by omega))


include m in
theorem paid (q : P.quiet v) : (P.hold v ∪ P.need v).card ≤ w D v := by
  by_cases g : ext D v
  swap
  · exact P.purePaid m g
  by_cases a : P.near v
  · exact P.nearPaid m g a
  have need (k) (b : k ∈ P.need v) (y) (f : p.c y = k) : horizontal F D v y := by
    by_contra n
    obtain ⟨u,e,l,_⟩ := (P.rescue m g b f n).resolve_right a
    exact (q u e).2 ⟨l,g⟩
  have off := inactive (p:=p) m (Stock.replace m v (D.B v) Subset.rfl g ∅ (by simp)).1
  have real (k) (b : k ∈ P.hold v) : (∃ i ∈ D.A v, p.c i = k) ∧ k ≠ 3 := by
    obtain ⟨i,f,rfl⟩ := mem_image.mp (P.subHold g b)
    exact ⟨⟨_,f,rfl⟩,fun t => off ((p.atX _).mp t ▸ f)⟩
  by_cases r : 2 ∈ P.hold v
  · obtain ⟨i,h,f⟩ := (real 2 r).1
    have no : ¬ (loaded D v ∨ (¬ P.near v ∧ ¬ p.sent D v ∧ ¬ p.fixed D v)) := by
      intro w
      rw [hold,if_neg (fun t => (P.sub _ t).2.1 g),if_pos ⟨g,w⟩] at r
      exact notMem_erase _ _ r
    have one : (D.B v).card = 1 := by
      have d := card_pos.mpr g
      by_contra! n
      exact no (.inl ⟨by omega,_,h⟩)
    have serve (k) (b : k ∈ P.hold v ∪ P.need v) (l : low k) (y) (e : p.c y = k) :
        horizontal F D v y := by
      rcases mem_union.mp b with u|u
      · obtain ⟨w,d,rfl⟩ := (real _ u).1
        exact ⟨_,mem_union_left _ (mem_image_of_mem _ d),p.guard w l y e⟩
      exact need _ u _ e
    have hi (t : 3 ∈ P.hold v ∪ P.need v) :=
      need 3 ((mem_union.mp t).resolve_left fun f => (real _ f).2 rfl) _ ((p.atX x).mpr rfl)
    by_cases t : p.fixed D v
    · obtain ⟨j,u,b⟩ := t
      have eq : p.c j = 2 := by
        rcases b with rfl|rfl
        · exact p.pair.2.1
        exact p.pair.2.2
      exact oneExt (p:=p) m one j u eq _ serve hi (or_assoc.mp (.inl b))
    refine oneExt (p:=p) m one i h f _ serve hi (.inr (.inr ?_))
    intro l
    exact P.subHold g ((mem_union.mp l).resolve_right (fun w => no (.inr ⟨a,P.unsent w,t⟩)))
  apply le_trans (card_le_card ?_) (protectedCostOfSupply p.h p.supply D v)
  intro k b
  rcases mem_union.mp b with t|t
  · obtain ⟨⟨i,h,rfl⟩,d⟩ := real _ t
    have f : p.c i ≠ 2 := fun e => r (e ▸ t)
    have l := (show ∀ k : C, k ≠ 3 → k ≠ 2 → low k by unfold low;decide) _ d f
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨h,.inr (p.guard _ l)⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,need _ t⟩)
end
end Relative.Packets.Shelter.Choice
