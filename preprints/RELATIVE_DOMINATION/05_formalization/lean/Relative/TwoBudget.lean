import Relative.TwoPlan
import Relative.SplitActive
import Relative.Absorb
namespace Relative.TwoPlan
open Finset Saturation
open scoped Classical
noncomputable section
variable {Y : Type} {F : Frame Y}
structure Scheme (F : Frame Y) where
  c : Y → C
  h : Valid F
  supply : ∀ k, ∃ s ∈ F.2, Absorb.Full c k s
  closedBlock : ∀ j x, c x = X j → ∀ y, y ∈ F.1 x ↔ c y = X j
  cross : ∀ i x, c x = A i → ∃ y, c y = A (!i) ∧ y ∉ F.1 x

structure Run (F : Frame Y) extends Scheme F where
  D : Stock Y (Finset Y)
  cov : D.Cover (sys F h)

namespace Run
variable (r : Run F)
abbrev H := r.D.H
abbrev Tok (Y : Type) := Y ⊕ Finset Y
def S (v : r.H) := (r.D.A v).disjSum (r.D.B v)
def row (t : Tok Y) := Sum.elim F.1 (fun s => if s ∈ F.2 then s else ∅) t
def hit (v : r.H) y := ∃ t ∈ r.S v, y ∈ row (F := F) t
def O (v : r.H) := (r.D.A v).image r.c
def base (v : r.H) := univ.filter (fun k => k ∈ r.O v ∨
  (v ∈ r.D.R ∧ ∀ u, r.D.J.Adj v u → k ∉ r.O u))
def Q (v : r.H) := if (r.base v).card < (r.S v).card then insert (A true) (r.base v) else r.base v

theorem sub v : r.O v ⊆ r.base v := fun _ m => mem_filter.mpr ⟨mem_univ _,.inl m⟩
theorem incl v : r.base v ⊆ r.Q v := by
  unfold Q;split
  · exact subset_insert ..
  exact Subset.rfl
theorem vert v (a : v ∈ r.D.R) y (n : ¬ r.hit v y) :
    ∃ u, r.D.J.Adj v u ∧ y ∈ r.D.A u := by
  rcases r.cov v a y with ⟨x,m,b⟩|⟨s,t,d,e⟩|z
  · exact (n ⟨.inl x,inl_mem_disjSum.mpr m,b⟩).elim
  · exact (n ⟨.inr s,inr_mem_disjSum.mpr t,by simp [row,d,e]⟩).elim
  exact z
theorem req v k (a : k ∈ r.base v) (n : k ∉ r.O v) :
    v ∈ r.D.R ∧ (∀ u, r.D.J.Adj v u → k ∉ r.O u) ∧
      ∀ y, r.c y = k → r.hit v y := by
  obtain ⟨m,d⟩ := (mem_filter.mp a).2.resolve_left n
  refine ⟨m,d,?_⟩
  intro y e
  by_contra b
  obtain ⟨u,j,t⟩ := r.vert v m y b
  exact d _ j (mem_image.mpr ⟨y,t,e⟩)
theorem lib (h : Valid F) (t : Tok Y) (n : (row (F := F) t).Nonempty) :
    row (F := F) t ∈ F.2 := by
  cases t with
  | inl x => exact h.2.2.1 _
  | inr s =>
    by_cases m : s ∈ F.2
    · simp [row,m]
    simp [row,m] at n

theorem pay v (b : Finset C) (g : ∀ k ∈ b, ∀ y, r.c y = k → r.hit v y) :
    b.card ≤ (r.S v).card := by
  let L := ((r.S v).image (row (F := F))).filter (· ∈ F.2)
  choose f m a using r.supply
  have rank : Rank F.2 (Fintype.card C) (fun _ => True) := r.h.2.2.2
  refine (Absorb.budget rank L (fun _ t => (mem_filter.mp t).2) b
    (c := r.c) ?_ f m a).trans ((card_filter_le ..).trans card_image_le)
  intro k d y e
  obtain ⟨t,u,p⟩ := g k d y e
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ u,lib r.h _ ⟨y,p⟩⟩,p⟩

theorem uniq v (j : Bool) (m : X j ∈ r.base v) :
    ∀ y, r.c y = X j → r.hit v y := by
  by_cases b : X j ∈ r.O v
  · obtain ⟨x,t,e⟩ := mem_image.mp b
    exact fun y a => ⟨.inl x,inl_mem_disjSum.mpr t,(r.closedBlock j _ e y).mpr a⟩
  exact (r.req _ _ m b).2.2

def looseSet v := (r.base v \ r.O v).filter (fun c => c.1 = false)

theorem outside v j (t : X j ∈ r.looseSet v) y (e : r.c y = X j) :
    ∃ s ∈ r.D.B v, s ∈ F.2 ∧ y ∈ s := by
  obtain ⟨p,n⟩ := mem_sdiff.mp (mem_filter.mp t).1
  obtain ⟨s,u,g⟩ := (r.req _ _ p n).2.2 y e
  cases s with
  | inl i =>
    have f := (r.closedBlock j y e i).mp (r.h.2.1 _ _ g)
    exact (n (mem_image.mpr ⟨_,inl_mem_disjSum.mp u,f⟩)).elim
  | inr s =>
    by_cases h : s ∈ F.2
    · exact ⟨_,inr_mem_disjSum.mp u,h,by simpa [row,h] using g⟩
    simp [row,h] at g

theorem tickets v : (r.looseSet v).card ≤ (r.D.B v).card := by
  choose f m a using r.supply
  have rank : Rank F.2 (Fintype.card C) (fun _ => True) := r.h.2.2.2
  refine (Absorb.budget rank ((r.D.B v).filter (· ∈ F.2))
    (fun _ t => (mem_filter.mp t).2) (r.looseSet v)
    (c := r.c) ?_ f m a).trans (card_filter_le ..)
  rintro ⟨_|_,j⟩ d y e
  · obtain ⟨s,u,t,w⟩ := r.outside _ j d y e
    exact ⟨s,mem_filter.mpr ⟨u,t⟩,w⟩
  exact Bool.noConfusion (mem_filter.mp d).2

theorem charge v (b : Finset C) (s : b ⊆ r.base v)
    (a : ∀ i, A i ∈ b → A i ∈ r.O v) :
    b.card ≤ (r.O v).card + (r.looseSet v).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  rintro ⟨_|_,j⟩ t
  · by_cases m : X j ∈ r.O v
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨s t,m⟩,rfl⟩)
  exact mem_union_left _ (a j t)

theorem cost v : (r.O v).card + (r.looseSet v).card ≤ (r.S v).card := by
  rw [S,card_disjSum]
  exact Nat.add_le_add card_image_le (r.tickets v)
end Run
end
end Relative.TwoPlan
