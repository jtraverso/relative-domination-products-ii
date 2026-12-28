import Relative.FlexSource
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace ReserveKit.Choice
open Wheel
variable {p : ReserveKit F x} {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem purePaid (z : ¬ ext D v) :
    (P.hold v ∪ P.need v).card ≤ w D v := by
  by_cases t : v ∈ D.R
  swap
  · exact (card_le_card (union_subset Subset.rfl
      (fun _ b => (t (P.targets b).1).elim))).trans (P.holdCost v)
  have E := not_nonempty_iff_eq_empty.mp (show ¬ (D.B v).Nonempty from z)
  have fit := Stock.one m v
  rw [E,card_empty,add_zero] at fit
  have n := inactive (p := p) m t
  by_cases s : P.pick v
  · rw [union_eq_left.mpr (P.preserved m s)]
    exact P.holdCost v
  rw [hold,if_neg z,if_neg s,w,E,card_empty,add_zero]
  by_cases l : (D.A v).card = 3
  · rw [if_pos (show trim D v from ⟨t,l⟩)]
    have bound := card_le_card (show
      ((D.A v).image p.c).erase (p.c x) ∪ P.need v ⊆ univ.erase (p.c x) from
        fun i a => mem_erase.mpr ⟨by
          rintro rfl
          exact (mem_union.mp a).elim (notMem_erase _ _) (P.noX m z),mem_univ _⟩)
    exact bound.trans (by rw [l];simp [C])
  rw [if_neg (show ¬ trim D v from fun a => l a.2)]
  by_cases g : exposed F p.c p.secure p.watch (D.A v)
  · obtain ⟨cx,d⟩ := P.other _ ⟨t,z,g⟩ s
    have sub : P.need v ⊆ (D.A v).image p.c := by
      intro k b
      rcases mem_insert.mp (P.restrict d b) with rfl|f
      · have diff : (2 : C) ≠ p.c x := by rw [cx];decide
        rcases p.guard 2 diff with ⟨i,u,f,r⟩|w
        · rw [← u] at r b diff
          obtain ⟨j,a,e⟩ := emptyRow z (P.stableRow m b (.inr ⟨r,diff⟩))
          exact mem_image.mpr ⟨j,a,(f _ (p.h.2.1 _ _ e)).trans u⟩
        obtain ⟨y,c,miss⟩ := g.2.2.2
        have r := w y c
        rw [← c] at r b diff
        obtain ⟨j,a,e⟩ := emptyRow z (P.stableRow m b (.inr ⟨r,diff⟩))
        exact (miss j a e).elim
      exact (P.noX m z ((show k = p.c x from (mem_singleton.mp f).trans cx.symm) ▸ b)).elim
    rw [union_eq_left.mpr sub]
    exact card_image_le
  have q := p.pure (D.A v) (by omega) n g
  apply le_trans (card_le_card (union_subset subset_union_left ?_)) q
  intro k b
  have d : k ≠ p.c x := fun a => P.noX m z (a ▸ b)
  rcases p.guard k d with ⟨y,u,f,r⟩|w
  · rw [← u] at r b d
    obtain ⟨i,a,j⟩ := emptyRow z (P.stableRow m b (.inr ⟨r,d⟩))
    exact mem_union_left _ (mem_image.mpr ⟨i,a,(f i (p.h.2.1 _ _ j)).trans u⟩)
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y a
  have r := w y a
  rw [← a] at r b d
  obtain ⟨i,l,j⟩ := emptyRow z (P.stableRow m b (.inr ⟨r,d⟩))
  exact ⟨_,mem_image_of_mem _ l,j⟩

end ReserveKit.Choice
end
end Relative.Packets
