import Relative.Twin
namespace Relative.Packets.Twin
open Finset Saturation Absorb Wheel
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X} (p : Twin F x)
variable {D : Stock X (Finset X)} {v u : D.H} (m : D.Minimal (sys F p.h) 4)

theorem wholeCost (D : Stock X (Finset X)) (v : D.H) :
    (whole F p.c D v).card ≤ w D v := by
  choose s lib full using p.supply
  obtain ⟨a,b⟩ := Packets.entries p.h D v
  exact (budget (c := p.c) p.h.2.2.2 _ a _ (fun _ r => (mem_filter.mp r).2)
    s lib full).trans b

theorem holdCost (v : D.H) : (p.hold D v).card ≤ w D v := by
  unfold hold w
  split
  · rename_i s
    rw [s.2.2.1.1]
    exact card_le_two.trans (Nat.le_add_right ..)
  split
  · exact card_image_le.trans ((card_filter_le ..).trans (Nat.le_add_right ..))
  exact card_image_le.trans (Nat.le_add_right ..)

include m in
theorem rescue (a : ext D v) {k} (b : k ∈ p.need D v) {y} (f : p.c y = k)
    (n : ¬ horizontal F D v y) :
    (∃ t, D.J.Adj v t ∧ p.leaf D t ∧ y ∈ D.A t) ∨
      (p.near D v ∧ y ≠ p.a ∧ y ≠ p.b ∧ y ≠ p.pivot) := by
  subst k
  rcases (p.loss m b n).2 with ⟨t,e,g,_,r,d⟩|h
  · have z := Stock.two m (D.J.symm e)
    have j := card_pos.mpr a
    have w1 := card_pos.mpr g
    have w2 := card_pos.mpr (show (D.A t).Nonempty from ⟨_,r⟩)
    refine .inl ⟨t,e,⟨g,by unfold w;omega,?_⟩,r⟩
    apply eq_empty_of_forall_notMem
    intro l f
    have sub : p.hold D t ⊆ (D.A t).image p.c := by
      rw [hold,if_neg (fun q => q.2.1 g)]
      split
      · exact image_mono _ (filter_subset ..)
      exact Subset.rfl
    obtain ⟨i,m',rfl⟩ := mem_image.mp (sub f)
    exact d (card_le_one.mp (show (D.A t).card ≤ 1 by omega) _ m' _ r ▸ f)
  exact .inr h

include m in
theorem nearPaid (g : ext D v) (q : p.quiet D v) (a : p.near D v) :
    (p.hold D v ∪ p.need D v).card ≤ w D v := by
  have t := card_pos.mpr g
  have h := p.restrict a
  have f : p.hold D v = (D.A v).image p.c := by
    rw [hold,if_neg (fun w => w.2.1 g),if_neg (fun w => w.2 a)]
  rw [f]
  by_cases r : (p.need D v).card ≤ (D.B v).card
  · exact (card_union_le ..).trans (Nat.add_le_add card_image_le r)
  have b : (p.need D v).card ≤ 2 := (card_le_card h).trans card_le_two
  have one : (D.B v).card = 1 := by omega
  have eq := eq_of_subset_of_card_le h (card_le_two.trans (by omega))
  have n : 2 ∈ p.need D v := by rw [eq];decide
  have z : 3 ∈ p.need D v := by rw [eq];decide
  let S := (D.A v).filter fun i => low (p.c i)
  have small : S.card < (D.A v).card := by
    by_contra! big
    have d := eq_of_subset_of_card_le (show S ⊆ D.A v from filter_subset ..) big
    have l (i) (r : i ∈ D.A v) : low (p.c i) :=
      (mem_filter.mp (show i ∈ S from d.symm ▸ r)).2
    obtain ⟨s,e⟩ := card_eq_one.mp one
    have mX := (mem_filter.mp (p.wholeLow m z (by decide))).2 x ((p.atX x).mpr rfl)
    have hit := exteriorOnly mX (by
      intro i r u
      have iX : i = x := mem_singleton.mp (p.iso ▸ p.h.2.1 _ _ u)
      have t := l i r
      rw [low,(p.atX i).mpr iX] at t
      exact (by decide : ¬ ((3 : C) = 0 ∨ (3 : C) = 1)) t) e
    obtain ⟨u,edge,j⟩ := a
    obtain ⟨y,hy,_,no⟩ := j.2.2.1.2.2.2.2.2
    have hor : horizontal F D v y := by
      by_contra miss
      rcases p.rescue m g n (p.high y hy) miss with ⟨i,w,k,_⟩|⟨_,r,t,_⟩
      · exact (q i w).2 ⟨k,g⟩
      exact hy.elim r t
    have Y := exteriorOnly hor (fun i w => no i (l i w)
      (j.2.2.2 v (D.J.symm edge) g i w (l i w))) e
    have ap := p.apart _ hit.1 hit.2
    exact (hy.elim (fun a => a.symm ▸ ap.1) (fun a => a.symm ▸ ap.2)) Y.2
  have sub : (D.A v).image p.c ∪ p.need D v ⊆ S.image p.c ∪ p.need D v := by
    apply union_subset _ subset_union_right
    intro k u
    obtain ⟨i,t,rfl⟩ := mem_image.mp u
    by_cases f : p.c i ∈ p.need D v
    · exact mem_union_right _ f
    rw [eq] at f
    have l := (show ∀ k : C, k ∉ ({2,3} : Finset C) → low k by unfold low;decide) _ f
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨t,l⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _ |>.trans ?_))
  unfold w
  omega

include m in
theorem paid (q : p.quiet D v) : (p.hold D v ∪ p.need D v).card ≤ w D v := by
  by_cases g : ext D v
  swap
  · exact p.purePaid m g
  by_cases a : p.near D v
  · exact p.nearPaid m g q a
  apply le_trans (card_le_card ?_) (protectedCostOfSupply p.h p.supply D v)
  intro k b
  rcases mem_union.mp b with r|r
  · rw [hold,if_neg (fun w => w.2.1 g),if_pos ⟨g,a⟩] at r
    obtain ⟨i,t,rfl⟩ := mem_image.mp r
    obtain ⟨l,f⟩ := mem_filter.mp t
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨l,f.elim (p.guards i) Or.inl⟩))
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y d
  by_contra n
  rcases p.rescue m g r d n with ⟨u,e,l,_⟩|w
  · exact (q u e).2 ⟨l,g⟩
  exact a w.1
include m in
theorem unique (b : p.leaf D v) (e : D.J.Adj v u) (a : ext D u)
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
end Relative.Packets.Twin
