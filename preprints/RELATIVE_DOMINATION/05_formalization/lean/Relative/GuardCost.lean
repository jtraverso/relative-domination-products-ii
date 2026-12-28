import Relative.Packets
import Relative.Replace
namespace Relative.Packets
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} (F : Frame X) (c : X → C)

def inside (i : X) := ∀ y ∈ F.1 i, c y = c i
def safe (i : X) := inside F c i ∨ Full c (c i) (F.1 i)
def colors (L : Finset (Finset X)) := univ.filter fun k => Serves L k c

structure Pattern : Prop where
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  guard : ∀ k, (∃ i, c i = k ∧ inside F c i) ∨ ∀ i, c i = k → Full c k (F.1 i)
  pure : ∀ S : Finset X, S.card < 4 → (∀ i ∈ S, F.1 i ≠ {i}) →
    (S.image c ∪ colors c (S.image F.1)).card ≤ S.card

variable (D : Stock X (Finset X))
def localRows (v : D.H) := (D.A v).image F.1 ∪ ((D.B v).filter (· ∈ F.2))
def whole (v : D.H) := colors c (localRows F D v)
def stable (v : D.H) := ((D.A v).filter (safe F c)).image c
def bill (v : D.H) := if v ∈ D.R then (D.A v).image c ∪ whole F c D v else (D.A v).image c
def bad (v : D.H) := w D v < (bill F c D v).card
def ext (v : D.H) := (D.B v).Nonempty
def keep (v : D.H) := if bad F c D v then stable F c D v else (D.A v).image c
def base (v : D.H) := if bad F c D v then stable F c D v ∪ whole F c D v else bill F c D v

variable {F c D} (h : Valid F) (p : Pattern F c) (m : D.Minimal (sys F h) 4)
include h in
theorem protectedCostOfSupply (supply : ∀ k, ∃ s ∈ F.2, Full c k s)
    (D : Stock X (Finset X)) (v : D.H) :
    (stable F c D v ∪ whole F c D v).card ≤ w D v := by
  choose s lib full using supply
  let patch := fun i => if inside F c i then s (c i) else F.1 i
  have ok (i) : patch i ∈ F.2 := by
    unfold patch
    split
    · exact lib _
    exact h.2.2.1 _
  have bigger (i) : F.1 i ⊆ patch i := by
    unfold patch
    split
    · rename_i a
      exact fun y t => full _ y (a y t)
    exact Subset.rfl
  let L := (D.A v).image patch ∪ ((D.B v).filter (· ∈ F.2))
  have cost : L.card ≤ w D v :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
  refine le_trans (budget (c := c) h.2.2.2 L ?_ _ ?_ s lib full) cost
  · intro t a
    rcases mem_union.mp a with b|b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp b
      exact ok i
    exact (mem_filter.mp b).2
  · intro k a y e
    rcases mem_union.mp a with b|b
    · obtain ⟨i,r,rfl⟩ := mem_image.mp b
      obtain ⟨u,t⟩ := mem_filter.mp r
      refine ⟨_,mem_union_left _ (mem_image_of_mem patch u),?_⟩
      rcases t with t|t
      · simp only [patch,if_pos t]
        exact full _ y e
      exact bigger i (t y e)
    obtain ⟨t,r,l⟩ := (mem_filter.mp b).2 y e
    rcases mem_union.mp r with u|u
    · obtain ⟨i,a,rfl⟩ := mem_image.mp u
      exact ⟨_,mem_union_left _ (mem_image_of_mem patch a),bigger i l⟩
    exact ⟨_,mem_union_right _ u,l⟩

include h p in
theorem protectedCost (D : Stock X (Finset X)) (v : D.H) :
    (stable F c D v ∪ whole F c D v).card ≤ w D v :=
  protectedCostOfSupply h p.supply D v

include h p in
theorem paid (D : Stock X (Finset X)) (v : D.H) :
    keep F c D v ⊆ base F c D v ∧ (base F c D v).card ≤ w D v := by
  unfold keep base
  split
  · exact ⟨subset_union_left,protectedCost h p D v⟩
  rename_i a
  refine ⟨?_,le_of_not_gt a⟩
  unfold bill
  split
  · exact subset_union_left
  exact Subset.rfl

include m p in
theorem mixed {v : D.H} (b : bad F c D v) : ext D v ∧ (D.A v).Nonempty := by
  have r : v ∈ D.R := by
    by_contra n
    rw [bad,bill,if_neg n] at b
    exact (not_lt_of_ge (card_image_le.trans (Nat.le_add_right ..))) b
  rw [bad,bill,if_pos r] at b
  constructor
  · by_contra ne
    have e := not_nonempty_iff_eq_empty.mp (show ¬ (D.B v).Nonempty from ne)
    have a := Stock.one m v
    rw [e,card_empty,add_zero] at a
    have t := p.pure (D.A v) a (by
      intro i l z
      obtain ⟨y,f,g,_⟩ := Stock.privateReal m v r i l
      exact g (mem_singleton.mp (z ▸ (show y ∈ F.1 i from f))))
    simp only [w,whole,localRows,e,filter_empty,union_empty,card_empty,add_zero] at b
    exact (not_lt_of_ge t) b
  · by_contra ne
    have e := not_nonempty_iff_eq_empty.mp ne
    have t := protectedCost h p D v
    simp only [stable,e,filter_empty,image_empty,empty_union] at b t
    exact (not_lt_of_ge t) b
end
end Relative.Packets
