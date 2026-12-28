import Relative.RingHome
namespace Relative.Packets.Wheel
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} (p : Wheel F x)
variable (D : Stock X (Finset X))

variable {D} {v u : D.H}
variable (m : D.Minimal (sys F p.h.sat.1) 4)

theorem cannot {y} (s : p.save D v y) (d : p.c y ∉ ({2,3} : Finset C)) :
    x ∉ F.1 y ∧ p.r 5 ∉ F.1 y ∧ p.r 7 ∉ F.1 y := by
  have ne : y ≠ x := by rintro rfl;rw [p.atX] at d;exact d (by decide)
  obtain ⟨i,rfl⟩ := p.index ne
  rw [atRow] at d
  have a : tag i = 0 ∨ tag i = 1 :=
    (show ∀ k : C, k ∉ ({2,3} : Finset C) → k = 0 ∨ k = 1 by decide) _ d
  have n : i ≠ 6 := by
    rintro rfl
    rcases s with g|⟨_,t⟩
    · have b := g (p.r 2) (by rw [atRow,atRow];rfl)
      exact absurd ((p.mat _ _).mp b) (by change false ≠ true;decide)
    exact absurd (p.inj t) (by decide)
  exact ⟨fun b => away p.h ne b rfl,fun b => n ((facts p.chord).2.2.1 i a (.inl ((p.mat _ _).mp b))),
    fun b => n ((facts p.chord).2.2.1 i a (.inr ((p.mat _ _).mp b)))⟩

omit [Fintype X] in
theorem exteriorOnly {y} (a : horizontal F D v y) (d : ∀ i ∈ D.A v, y ∉ F.1 i)
    {s} (e : D.B v = {s}) : s ∈ F.2 ∧ y ∈ s := by
  obtain ⟨t,l,f⟩ := a
  rcases mem_union.mp l with b|b
  · obtain ⟨i,r,rfl⟩ := mem_image.mp b
    exact (d i r f).elim
  obtain ⟨r,u⟩ := mem_filter.mp b
  rw [e,mem_singleton] at r
  exact r ▸ (show t ∈ F.2 ∧ y ∈ t from ⟨u,f⟩)

theorem redLimit (a : (D.B v).card = 1)
    (all : ∀ i ∈ D.A v, p.save D v i ∧ p.c i ∉ ({2,3} : Finset C))
    (hx : horizontal F D v x) (h5 : horizontal F D v (p.r 5))
    (h7 : horizontal F D v (p.r 7)) : False := by
  obtain ⟨s,e⟩ := card_eq_one.mp a
  have miss i b := p.cannot (all i b).1 (all i b).2
  obtain ⟨lib,f⟩ := exteriorOnly hx (fun i b => (miss i b).1) e
  exact p.noRed lib f (exteriorOnly h5 (fun i b => (miss i b).2.1) e).2
    (exteriorOnly h7 (fun i b => (miss i b).2.2) e).2

include m in
theorem nearPaid (g : ext D v) (q : p.quiet D v) (a : p.near D v) :
    (p.hold D v ∪ p.need D v).card ≤ w D v := by
  have t := card_pos.mpr g
  have h := p.restrict a
  by_cases r : (p.need D v).card ≤ (D.B v).card
  · apply le_trans (card_union_le ..)
    rw [hold,if_pos g]
    exact Nat.add_le_add (card_image_le.trans (card_filter_le ..)) r
  have b : (p.need D v).card ≤ 2 := (card_le_card h).trans card_le_two
  have one : (D.B v).card = 1 := by omega
  have eq := eq_of_subset_of_card_le h (card_le_two.trans (by omega))
  have n : 2 ∈ p.need D v := by rw [eq];decide
  have z : 3 ∈ p.need D v := by rw [eq];decide
  have l : horizontal F D v (p.r 7) := by
    by_contra f
    exact absurd (p.inj (p.across m g q n (p.atRow 7) f).2) (by decide)
  let S := (D.A v).filter fun i => p.save D v i ∧ p.c i ∉ ({2,3} : Finset C)
  have small : S.card < (D.A v).card := by
    by_contra! big
    have d := eq_of_subset_of_card_le (show S ⊆ D.A v from filter_subset ..) big
    exact p.redLimit one (fun i m => (mem_filter.mp (show i ∈ S from d.symm ▸ m)).2)
      (p.requiredX m z) (p.requiredFive m n) l
  have sub : p.hold D v ∪ p.need D v ⊆ S.image p.c ∪ p.need D v := by
    apply union_subset _ subset_union_right
    rw [hold,if_pos g]
    intro k u
    obtain ⟨i,j,rfl⟩ := mem_image.mp u
    by_cases f : p.c i ∈ p.need D v
    · exact mem_union_right _ f
    rw [eq] at f
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
      ⟨(mem_filter.mp j).1,(mem_filter.mp j).2,f⟩))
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
  apply le_trans (card_le_card ?_) (p.wholeCost D v)
  intro k b
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y d
  rcases mem_union.mp b with r|r
  · rw [hold,if_pos g] at r
    obtain ⟨i,t,rfl⟩ := mem_image.mp r
    have s := (mem_filter.mp t).2.resolve_right (fun e => a e.1)
    exact ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_filter.mp t).1),s y d⟩
  exact by_contra fun n => a (p.across m g q r d n).1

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
end Relative.Packets.Wheel
