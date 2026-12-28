import Relative.HeavyPure
namespace Relative.Packets.Heavy
open Finset Saturation Absorb Wheel
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X} (p : Heavy F x)
variable {D : Stock X (Finset X)} {v u : D.H} (m : D.Minimal (sys F p.h) 4)

theorem atMost {U : Finset C} {k : C} (n : k ∉ U) : U.card ≤ 3 := by
  apply le_trans (card_le_card (show U ⊆ univ.erase k by
    intro i t
    exact mem_erase.mpr ⟨fun e => n (e ▸ t),mem_univ _⟩))
  exact (show ∀ k : C, (univ.erase k).card ≤ 3 by decide) _

include m in
theorem oneExt (b : (D.B v).card = 1) (i : X) (sel : i ∈ D.A v) (c : p.c i = 2)
    (R : Finset C) (serve : ∀ k ∈ R, low k → ∀ y, p.c y = k → horizontal F D v y)
    (hi : 3 ∈ R → horizontal F D v x) : R.card ≤ w D v := by
  obtain ⟨s,e⟩ := card_eq_one.mp b
  have g := card_pos.mp (show 0 < (D.B v).card by omega)
  have off := p.inactive m (Stock.replace m v (D.B v) Subset.rfl g ∅ (by simp)).1
  have pos := card_pos.mpr (show (D.A v).Nonempty from ⟨i,sel⟩)
  have cap := Stock.one m v
  unfold w
  by_cases d : 3 ∈ R
  · have t := exteriorOnly (hi d) (by
      intro j a w
      exact off (mem_singleton.mp (p.iso ▸ p.h.2.1 _ _ w) ▸ a)) e
    have real (k) (r : k ∈ R) (l : low k) : ∃ j ∈ (D.A v).erase i, p.c j = k := by
      obtain ⟨u,h⟩ := p.privateLow _ l
      obtain ⟨z,q,y⟩ := serve _ r l _ u
      rcases mem_union.mp q with a|a
      · obtain ⟨j,w,rfl⟩ := mem_image.mp a
        have f := (h j (p.h.2.1 _ _ y)).trans u
        refine ⟨j,mem_erase.mpr ⟨?_,w⟩,f⟩
        rintro rfl
        exact (show ∀ k : C, low k → k ≠ 2 by unfold low;decide) k l (f.symm.trans c)
      obtain ⟨w,_⟩ := mem_filter.mp a
      rw [e,mem_singleton] at w
      exact (p.apart _ t.1 t.2 _ l (w ▸ y)).elim
    have sub : R ⊆ ((D.A v).erase i).image p.c ∪ {2,3} := by
      intro k r
      by_cases h : low k
      · exact mem_union_left _ (mem_image.mpr (real k r h))
      exact mem_union_right _ ((show ∀ k : C, ¬ low k → k ∈ ({2,3} : Finset C) by unfold low;decide) _ h)
    have q := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_le_two))
    rw [card_erase_of_mem sel] at q
    omega
  by_cases l : (D.A v).card = 1
  swap
  · have := atMost d;omega
  have missing : 0 ∉ R ∨ 1 ∉ R := by
    by_contra! f
    have hit (y) (h : low (p.c y)) : s ∈ F.2 ∧ y ∈ s := by
      have r : p.c y ∈ R := h.elim (fun u => u.symm ▸ f.1) (fun u => u.symm ▸ f.2)
      apply exteriorOnly (serve _ r h _ rfl) _ e
      intro j a
      rw [card_le_one.mp l.le j a i sel]
      exact p.separate i c y h
    have u := (p.privateLow 0 (.inl rfl)).1
    exact p.ban _ (hit _ (.inl u)).1 fun y h => (hit y h).2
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
theorem paid (q : p.quiet D v) : (p.hold D v ∪ p.need D v).card ≤ w D v := by
  by_cases g : ext D v
  swap
  · exact p.purePaid m g
  by_cases j : loaded D v ∧ 2 ∉ p.need D v
  · have d := card_pos.mpr j.1.2
    have f := j.1.1
    refine le_trans (atMost (k:=2) ?_) (by unfold w;omega)
    intro h
    have r := (mem_union.mp h).resolve_right j.2
    rw [hold,if_pos g,if_pos j.1] at r
    obtain ⟨i,t,e⟩ := mem_image.mp r
    exact (show ∀ k : C, low k → k ≠ 2 by unfold low;decide) _ (mem_filter.mp t).2 e
  have need (k) (b : k ∈ p.need D v) (y) (f : p.c y = k) : horizontal F D v y := by
    by_contra n
    obtain ⟨u,e,l,_⟩ := (p.rescue m g b f n).resolve_right j
    exact (q u e).2 ⟨l,g⟩
  have real (k) (b : k ∈ p.hold D v) : (∃ i ∈ D.A v, p.c i = k) ∧ k ≠ 3 := by
    rw [hold,if_pos g] at b
    split at b
    · obtain ⟨i,f,rfl⟩ := mem_image.mp b
      exact ⟨⟨_,(mem_filter.mp f).1,rfl⟩,
        (show ∀ k : C, low k → k ≠ 3 by unfold low;decide) _ (mem_filter.mp f).2⟩
    exact ⟨mem_image.mp (mem_erase.mp b).2,(mem_erase.mp b).1⟩
  by_cases r : 2 ∈ p.hold D v
  · obtain ⟨i,h,f⟩ := (real 2 r).1
    have one : (D.B v).card = 1 := by
      have d := card_pos.mpr g
      by_contra! n
      have t : loaded D v := ⟨by omega,_,h⟩
      rw [hold,if_pos g,if_pos t] at r
      obtain ⟨i,t,e⟩ := mem_image.mp r
      exact (show ∀ k : C, low k → k ≠ 2 by unfold low;decide) _ (mem_filter.mp t).2 e
    refine p.oneExt m one i h f _ ?_ ?_
    · intro k a l y b
      rcases mem_union.mp a with u|u
      · obtain ⟨w,d,rfl⟩ := (real _ u).1
        exact ⟨_,mem_union_left _ (mem_image_of_mem _ d),p.guard w l y b⟩
      exact need _ u _ b
    intro t
    exact need 3 ((mem_union.mp t).resolve_left fun f => (real _ f).2 rfl) _ p.hi
  apply le_trans (card_le_card ?_) (protectedCostOfSupply p.h p.supply D v)
  intro k b
  rcases mem_union.mp b with t|t
  · obtain ⟨⟨i,h,rfl⟩,d⟩ := real _ t
    have f : p.c i ≠ 2 := fun e => r (e ▸ t)
    have l := (show ∀ k : C, k ≠ 3 → k ≠ 2 → low k by unfold low;decide) _ d f
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨h,.inr (p.guard _ l)⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,need _ t⟩)
end
end Relative.Packets.Heavy
