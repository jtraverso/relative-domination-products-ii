import Relative.RingLocal
import Relative.RingPure
namespace Relative.Packets.Wheel
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} (p : Wheel F x)
variable (D : Stock X (Finset X))

variable {D} {v u : D.H}
variable (m : D.Minimal (sys F p.h.sat.1) 4)

include m in
theorem requiredX (b : 3 ∈ p.need D v) : horizontal F D v x := by
  apply p.fixedRow m (p.atX.symm ▸ b)
  intro y q
  rw [p.atX] at q
  rw [p.singleColor y q]
  exact p.h.sat.1.1 _

include m in
theorem requiredFive (b : 2 ∈ p.need D v) : horizontal F D v (p.r 5) := by
  have t : p.c (p.r 5) = 2 := p.atRow _
  apply p.fixedRow m (t.symm ▸ b)
  rw [t]
  exact p.full 2 (by decide)

omit [Fintype X] in
theorem emptyRow {y} (z : ¬ ext D v) (a : horizontal F D v y) :
    ∃ i ∈ D.A v, y ∈ F.1 i := by
  obtain ⟨s,b,t⟩ := a
  rcases mem_union.mp b with q|q
  · obtain ⟨i,u,rfl⟩ := mem_image.mp q
    exact ⟨i,u,t⟩
  exact (z ⟨s,(mem_filter.mp q).1⟩).elim

include m in
theorem specialPaid (a : p.special D v) : p.need D v ⊆ p.hold D v := by
  intro k b
  rw [p.holds a]
  by_contra n
  have d : k = 2 ∨ k = 3 :=
    (show ∀ i : C, i ∉ ({0,1} : Finset C) → i = 2 ∨ i = 3 by decide) k n
  rcases d with rfl|rfl
  · have miss : ¬ horizontal F D v (p.r 7) := by
      intro t
      obtain ⟨i,l,j⟩ := emptyRow a.1 t
      rcases p.atPair a l with rfl|rfl <;> exact absurd ((p.mat _ _).mp j) (by change false ≠ true;decide)
    obtain ⟨u,e,t,l⟩ := p.source m b (p.atRow 7) miss
    exact l (p.seven t (fun _ => ⟨v,D.J.symm e,a⟩))
  obtain ⟨i,q,g⟩ := emptyRow a.1 (p.requiredX m b)
  rcases p.atPair a q with rfl|rfl <;> exact away p.h (p.ne _) g rfl

include m in
theorem purePaid (z : ¬ ext D v) :
    (p.hold D v ∪ p.need D v).card ≤ w D v := by
  by_cases a : p.special D v
  · rw [union_eq_left.mpr (p.specialPaid m a)]
    exact p.holdCost D v
  have E := not_nonempty_iff_eq_empty.mp (show ¬ (D.B v).Nonempty from z)
  rw [hold,if_neg z,if_neg a,w,E,card_empty,add_zero]
  by_cases t : v ∈ D.R
  swap
  · apply le_trans (b := ((D.A v).image p.c).card) _ card_image_le
    exact card_le_card (union_subset Subset.rfl (fun _ b => (t (p.targets b).1).elim))
  have fit := Stock.one m v
  rw [E,card_empty,add_zero] at fit
  have q := p.pureBill (D.A v) fit (by
    intro i l g
    obtain ⟨y,f,d,_⟩ := Stock.privateReal m v t i l
    exact d (mem_singleton.mp (g ▸ (show y ∈ F.1 i from f)))) (fun r => a ⟨z,r⟩)
  apply le_trans (card_le_card (union_subset subset_union_left ?_)) q
  intro k b
  rcases p.anchor k with ⟨y,d,f,g⟩|u
  · rw [← d] at g b
    obtain ⟨i,l,j⟩ := emptyRow z (p.fixedRow m b g)
    exact mem_union_left _ (mem_image.mpr ⟨i,l,(f i (p.h.sat.1.2.1 _ _ j)).trans d⟩)
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y d
  have l := u y d
  rw [← d] at l b
  obtain ⟨i,r,j⟩ := emptyRow z (p.fixedRow m b l)
  exact ⟨_,mem_image_of_mem _ r,j⟩

theorem wholeCost (D : Stock X (Finset X)) (v : D.H) :
    (whole F p.c D v).card ≤ w D v := by
  choose s lib full using p.supply
  obtain ⟨a,b⟩ := Packets.entries p.h.sat.1 D v
  exact (budget (c := p.c) p.h.sat.1.2.2.2 _ a _ (fun _ r => (mem_filter.mp r).2)
    s lib full).trans b

theorem blocked (g : ext D u) (l : w D u ≤ 2) {y} (a : y ∈ D.A u)
    (d : p.c y ∉ p.hold D u) : p.leaf D u := by
  have t := card_pos.mpr g
  have j := card_pos.mpr (show (D.A u).Nonempty from ⟨y,a⟩)
  unfold w at l
  refine ⟨g,by unfold w; omega,?_⟩
  rw [hold,if_pos g]
  apply eq_empty_of_forall_notMem
  intro k m
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have e := card_le_one.mp (show (D.A u).card ≤ 1 by omega) i (mem_filter.mp r).1 y a
  subst i
  rw [hold,if_pos g] at d
  exact d (mem_image_of_mem _ r)

include m in
theorem across (g : ext D v) (q : p.quiet D v) {k} (b : k ∈ p.need D v)
    {y} (f : p.c y = k) (n : ¬ horizontal F D v y) : p.near D v ∧ y = p.r 3 := by
  obtain ⟨u,e,a,l⟩ := p.source m b f n
  rw [← f] at l
  by_cases z : ext D u
  · have t := Stock.two m (D.J.symm e)
    have j := card_pos.mpr g
    exact ((q u e).2 ⟨p.blocked z (by unfold w;omega) a l,g⟩).elim
  by_cases s : p.special D u
  · refine ⟨⟨u,e,s⟩,?_⟩
    rcases p.atPair s a with rfl|rfl
    · rw [p.holds s,atRow] at l
      exact (l (by decide)).elim
    rfl
  rw [hold,if_neg z,if_neg s] at l
  exact (l (mem_image_of_mem _ a)).elim

end
end Relative.Packets.Wheel
