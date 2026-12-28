import Relative.Shelter
namespace Relative.Packets.Shelter.Choice
open Finset Saturation Absorb Wheel Heavy
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X} {p : Shelter F x}
variable {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem twice (b : 2 ∈ P.need v) {y z} (ne : y ≠ z)
    (hy : p.c y = 2) (hz : p.c z = 2)
    (ny : ¬ horizontal F D v y) (nz : ¬ horizontal F D v z)
    (force : ∀ i, i = y ∨ i = z → ∀ u, D.J.Adj v u → i ∈ D.A u →
      p.c i ∉ P.hold u → loaded D u) : False := by
  obtain ⟨u,e,r,d⟩ := P.source m b hy ny
  obtain ⟨t,f,h,g⟩ := P.source m b hz nz
  obtain ⟨_,_,few,un⟩ := nextTo (p:=p) m e (force _ (.inl rfl) _ e r d)
  have l := force _ (.inr rfl) _ f h g
  have eq := un _ f (card_pos.mp (by have := l.1;omega)) (.inr l)
  subst t
  exact ne (card_le_one.mp few _ r _ h)

include m in
theorem fill (z : ¬ ext D v) (b : 2 ∈ P.need v) (n : 2 ∉ (D.A v).image p.c) :
    2 ∈ whole F p.c D v := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y f
  by_contra miss
  by_cases t : 0 ∈ (D.A v).image p.c
  · have load (i) (u) (e : D.J.Adj v u) (a : i ∈ D.A u) (d : p.c i ∉ P.hold u) :=
      (P.lost m a d).2.resolve_right (fun h => h.1 ⟨v,D.J.symm e,t⟩)
    obtain ⟨u,e,a,d⟩ := P.source m b f miss
    have few := (nextTo (p:=p) m e (load _ _ e a d)).2.1
    obtain ⟨i,r,g⟩ := mem_image.mp t
    obtain ⟨j,k,h,hj,hk,mj,mk⟩ := p.gap i g
    have no (w) (o : w ∉ F.1 i) : ¬ horizontal F D v w := by
      intro s
      obtain ⟨l,a,h⟩ := emptyRow z s
      exact o (card_le_one.mp few l a i r ▸ h)
    exact P.twice m b h hj hk (no _ mj) (no _ mk) (fun l _ => load l)
  have no (w) (o : w = p.a ∨ w = p.b) : ¬ horizontal F D v w := by
    intro s
    obtain ⟨i,a,h⟩ := emptyRow z s
    have u : p.c i ≠ 3 := fun e => inactive (p:=p) m (P.targets b).1 ((p.atX i).mp e ▸ a)
    have eq := (show ∀ k : C, k ≠ 3 → k ≠ 2 → k ≠ 0 → k = 1 by decide) _ u
      (fun e => n (mem_image.mpr ⟨_,a,e⟩)) (fun e => t (mem_image.mpr ⟨_,a,e⟩))
    exact (p.far _ o).2 _ eq (p.h.2.1 _ _ h)
  refine P.twice m b p.pair.1 p.pair.2.1 p.pair.2.2 (no _ (.inl rfl)) (no _ (.inr rfl)) ?_
  intro i l u _ a d
  exact (P.lost m a d).2.resolve_right (fun w => l.elim w.2.1 w.2.2.1)

include m in
theorem purePaid (z : ¬ ext D v) : (P.hold v ∪ P.need v).card ≤ w D v := by
  have E := not_nonempty_iff_eq_empty.mp (show ¬ (D.B v).Nonempty from z)
  rw [w,E,card_empty,add_zero]
  by_cases s : P.pick v
  · have sub : P.need v ⊆ {0,1} := by
      intro k b
      by_contra n
      have t := (show ∀ k : C, k ∉ ({0,1} : Finset C) → k = 2 ∨ k = 3 by decide) k n
      have e := t.resolve_right fun f => P.noX m z (f ▸ b)

      obtain ⟨y,f,g⟩ := (P.sub _ s).2.2.1.2.2.2.2.2.2
      obtain ⟨u,a,r,d⟩ := P.source m b (f.trans e.symm) (fun w => by
        obtain ⟨i,h,l⟩ := emptyRow z w
        exact g _ h l)
      rcases (P.lost m r d).2 with l|h
      · have small := (nextTo (p:=p) m a l).2.1
        have := (P.sub _ s).2.2.1.1
        omega
      rcases h.2.2.2 with w|w
      · exact P.sep _ s _ a w
      exact w.2 ⟨_,D.J.symm a,s⟩
    rw [hold,if_pos s,union_eq_left.mpr sub,(P.sub _ s).2.2.1.1]
    exact card_le_two
  rw [hold,if_neg s,if_neg (fun a => z a.1)]
  by_cases r : v ∈ D.R
  swap
  · exact (card_le_card (union_subset Subset.rfl (fun _ b => (r (P.targets b).1).elim))).trans card_image_le
  have a := inactive (p:=p) m r
  by_cases small : (D.A v).card ≤ 2
  swap
  · apply le_trans (card_le_card (show (D.A v).image p.c ∪ P.need v ⊆ univ.erase 3 from ?_))
    · exact le_trans (show (univ.erase (3 : C)).card ≤ 3 by decide) (by omega)
    intro t b
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp b with f|f
    · obtain ⟨i,l,h⟩ := mem_image.mp f
      exact a ((p.atX i).mp h ▸ l)
    exact P.noX m z f

  rcases p.price _ small a with t|t
  · apply le_trans (card_le_card (union_subset subset_union_left ?_)) t
    intro k b
    by_cases f : k ∈ (D.A v).image p.c
    · exact mem_union_left _ f
    have q : k ∈ whole F p.c D v := by
      by_cases h : k = 2
      · subst k;exact P.fill m z b f
      exact P.wholeLow m b h
    simp only [whole,localRows,E,filter_empty,union_empty] at q
    exact mem_union_right _ q
  have sub : P.need v ⊆ (D.A v).image p.c := by
    intro k b
    rcases (show ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) k with rfl|rfl|rfl|rfl
    · have w := P.other v ⟨r,z,t,P.unsent b⟩ s
      exact absurd (P.restrict w b) (by decide)
    · exact t.2.2.1
    · exact t.2.1
    exact (P.noX m z b).elim
  rw [union_eq_left.mpr sub]
  exact card_image_le
end
end Relative.Packets.Shelter.Choice
