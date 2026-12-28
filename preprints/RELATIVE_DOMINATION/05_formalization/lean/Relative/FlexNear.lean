import Relative.FlexPure
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace ReserveKit.Choice
open Wheel
variable {p : ReserveKit F x} {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

theorem wholeCost (D : Stock X (Finset X)) (v : D.H) :
    (whole F p.c D v).card ≤ w D v := by
  choose s lib full using p.supply
  obtain ⟨a,b⟩ := Packets.entries p.h D v
  exact (budget (c := p.c) p.h.2.2.2 _ a _ (fun _ r => (mem_filter.mp r).2)
    s lib full).trans b

theorem blocked (g : ext D u) (l : w D u ≤ 2) {y} (a : y ∈ D.A u)
    (d : p.c y ∉ P.hold u) : P.leaf u := by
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
theorem rescue (a : ext D u) {k} (b : k ∈ P.need u) {y} (f : p.c y = k)
    (n : ¬ horizontal F D u y) :
    (∃ t, D.J.Adj u t ∧ P.leaf t ∧ y ∈ D.A t) ∨ (P.near u ∧ ¬ p.watch y) := by
  obtain ⟨t,e,g,l⟩ := P.source m b f n
  have q := Stock.two m (D.J.symm e)
  have j := card_pos.mpr a
  by_cases z : ext D t
  · exact .inl ⟨_,e,P.blocked z (by unfold w;omega) g l,g⟩
  rcases (P.pureLoss m z g l).1 with ⟨_,w⟩|⟨_,w⟩
  · exact .inr ⟨⟨t,e,w⟩,((P.sub t w).2.2.2.2.1 y g).1⟩
  have p' := w.2
  omega

include m in
theorem across (g : ext D v) (q : P.quiet v) {k} (b : k ∈ P.need v)
    {y} (f : p.c y = k) (n : ¬ horizontal F D v y) : P.near v ∧ ¬ p.watch y := by
  rcases P.rescue m g b f n with ⟨i,e,l,_⟩|t
  · exact ((q i e).2 ⟨l,g⟩).elim
  exact t

theorem taboo (a : (D.B v).card = 1) (all : ∀ i ∈ D.A v, low (p.c i))
    (h : ∀ y, p.marker y → horizontal F D v y) (f : ∀ y, p.watch y → horizontal F D v y) : False := by
  obtain ⟨s,e⟩ := card_eq_one.mp a
  have existsMarker : ∃ y, p.marker y := by
    by_contra! no
    obtain ⟨t,g,u⟩ := p.supply 3
    exact p.taboo t g (fun y r => (no y r).elim) (fun y w => u y (p.watched y w))
  have service (y) (r : p.marker y) : s ∈ F.2 ∧ y ∈ s :=
    exteriorOnly (h y r) (fun i b => (p.separate i (all i b)).1 y r) e
  obtain ⟨y,r⟩ := existsMarker
  exact p.taboo s (service y r).1 (fun z w => (service z w).2) (fun j t =>
    (exteriorOnly (f j t) (fun i b => (p.separate i (all i b)).2 j t) e).2)

include m in
theorem nearPaid (g : ext D v) (q : P.quiet v) (a : P.near v) :
    (P.hold v ∪ P.need v).card ≤ w D v := by
  have t := card_pos.mpr g
  have h := P.restrict a
  by_cases r : (P.need v).card ≤ (D.B v).card
  · apply le_trans (card_union_le ..)
    rw [hold,if_pos g]
    exact Nat.add_le_add (card_image_le.trans (card_filter_le ..)) r
  have b : (P.need v).card ≤ 2 := (card_le_card h).trans card_le_two
  have one : (D.B v).card = 1 := by omega
  have eq := eq_of_subset_of_card_le h (card_le_two.trans (by omega))
  have n : 2 ∈ P.need v := by rw [eq];decide
  have z : 3 ∈ P.need v := by rw [eq];decide
  have l : ∀ y, p.watch y → horizontal F D v y := by
    intro y t
    by_contra f
    exact (P.across m g q z (p.watched y t) f).2 t
  let S := (D.A v).filter fun i => P.save v i ∧ p.c i ∉ ({2,3} : Finset C)
  have small : S.card < (D.A v).card := by
    by_contra! big
    have d := eq_of_subset_of_card_le (show S ⊆ D.A v from filter_subset ..) big
    apply taboo (p := p) one _ (P.needZ m n) l
    intro i u
    have m' := (mem_filter.mp (show i ∈ S from d.symm ▸ u)).2.2
    exact (show ∀ k : C, k ∉ ({2,3} : Finset C) → low k by unfold low;decide) _ m'
  have sub : P.hold v ∪ P.need v ⊆ S.image p.c ∪ P.need v := by
    apply union_subset _ subset_union_right
    rw [hold,if_pos g]
    intro k u
    obtain ⟨i,j,rfl⟩ := mem_image.mp u
    by_cases f : p.c i ∈ P.need v
    · exact mem_union_right _ f
    rw [eq] at f
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
      ⟨(mem_filter.mp j).1,(mem_filter.mp j).2,f⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _ |>.trans ?_))
  unfold w
  omega

include m in
theorem paid (q : P.quiet v) : (P.hold v ∪ P.need v).card ≤ w D v := by
  by_cases g : ext D v
  swap
  · exact P.purePaid m g
  by_cases a : P.near v
  · exact P.nearPaid m g q a
  apply le_trans (card_le_card ?_) (protectedCostOfSupply p.h p.supply D v)
  intro k b
  rcases mem_union.mp b with r|r
  · rw [hold,if_pos g] at r
    obtain ⟨i,t,rfl⟩ := mem_image.mp r
    have s := (mem_filter.mp t).2.resolve_right (fun e => a e.1)
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp t).1,p.valid i s⟩))
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y d
  exact by_contra fun n => a (P.across m g q r d n).1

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

end ReserveKit.Choice
end
end Relative.Packets
