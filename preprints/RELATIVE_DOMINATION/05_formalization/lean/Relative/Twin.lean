import Relative.MidSplit
namespace Relative.Packets
open Finset Saturation Absorb Wheel
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}

/-- A pair may retain the two low colors if it can recover color 2
through an uncovered row which its remaining low color cannot reach. -/
def twinPair (F : Frame X) (c : X → C) (a b : X) (S : Finset X) :=
  S.card = 2 ∧ 2 ∈ S.image c ∧ a ∉ S ∧ b ∉ S ∧
    (∃ i ∈ S, low (c i)) ∧ ∃ y, (y = a ∨ y = b) ∧ (∀ i ∈ S, y ∉ F.1 i) ∧
      ∀ j, low (c j) → c j ∈ S.image c → y ∉ F.1 j

structure Twin (F : Frame X) (x : X) where
  h : Valid F
  iso : F.1 x = {x}
  c : X → C
  atX : ∀ i, c i = 3 ↔ i = x
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  guards : ∀ i, low (c i) → safe F c i
  a : X
  b : X
  ne : a ≠ b
  high : ∀ i, i = a ∨ i = b → c i = 2
  apart : ∀ s ∈ F.2, x ∈ s → a ∉ s ∧ b ∉ s
  pivot : X
  inner : c pivot = 2 ∧ inside F c pivot
  price : ∀ S : Finset X, S.card ≤ 2 → x ∉ S →
    (S.image c ∪ colors c (S.image F.1)).card ≤ S.card ∨ twinPair F c a b S
  fixed : ∀ S : Finset X, twinPair F c a b S → pivot ∉ S

namespace Twin
variable (p : Twin F x) (D : Stock X (Finset X))
def pick (v : D.H) := v ∈ D.R ∧ ¬ ext D v ∧ twinPair F p.c p.a p.b (D.A v) ∧
  ∀ u, D.J.Adj v u → ext D u → ∀ i ∈ D.A u, low (p.c i) → p.c i ∈ (D.A v).image p.c
def near (v : D.H) := ∃ u, D.J.Adj v u ∧ p.pick D u
def hold (v : D.H) : Finset C :=
  if p.pick D v then {0,1} else if ext D v ∧ ¬ p.near D v then
    ((D.A v).filter fun i => low (p.c i) ∨ inside F p.c i).image p.c else (D.A v).image p.c
def leaf (v : D.H) := ext D v ∧ w D v = 2 ∧ p.hold D v = ∅
def need := @wants D.H D.fin D.J D.R (p.hold D)
def quiet (v : D.H) := ∀ u, D.J.Adj v u →
  ¬ (p.leaf D v ∧ ext D u) ∧ ¬ (p.leaf D u ∧ ext D v)
variable {D} {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

theorem holds (s : p.pick D v) : p.hold D v = {0,1} := by rw [hold,if_pos s]
theorem targets {k} (b : k ∈ p.need D v) : v ∈ D.R ∧ ∀ u, D.J.Adj v u → k ∉ p.hold D u := by
  letI := D.fin
  exact (mem_filter.mp b).2
theorem restrict (a : p.near D v) : p.need D v ⊆ {2,3} := by
  obtain ⟨u,e,s⟩ := a
  intro k b
  have d := (p.targets b).2 _ e
  rw [p.holds s] at d
  exact (show ∀ k : C, k ∉ ({0,1} : Finset C) → k ∈ ({2,3} : Finset C) by decide) k d
theorem retained {i} (a : i ∈ D.A v) (f : low (p.c i)) : p.c i ∈ p.hold D v := by
  unfold hold
  split
  · exact (show ∀ k : C, low k → k ∈ ({0,1} : Finset C) by unfold low;decide) _ f
  split
  · exact mem_image_of_mem _ (mem_filter.mpr ⟨a,.inl f⟩)
  exact mem_image_of_mem _ a

include m in
theorem inactive (g : v ∈ D.R) : x ∉ D.A v := by
  intro a
  obtain ⟨i,t,n,_⟩ := Stock.privateReal m v g x a
  exact n (mem_singleton.mp (p.iso ▸ (show i ∈ F.1 x from t)))

include m in
theorem loss {y} (b : p.c y ∈ p.need D v) (n : ¬ horizontal F D v y) :
    p.c y = 2 ∧ ((∃ u, D.J.Adj v u ∧ ext D u ∧ ¬ p.near D u ∧ y ∈ D.A u ∧ p.c y ∉ p.hold D u) ∨
      (p.near D v ∧ y ≠ p.a ∧ y ≠ p.b ∧ y ≠ p.pivot)) := by
  obtain ⟨r,d⟩ := p.targets b
  rcases m.bad.1 v r y with ⟨i,a,t⟩|⟨s,a,t⟩|⟨u,j,a⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem F.1 a),t⟩).elim
  · exact (n ⟨_,mem_union_right _ (mem_filter.mpr ⟨a,t.1⟩),t.2⟩).elim
  have off := d u j
  have notLow : ¬ low (p.c y) := fun f => off (p.retained a f)
  have alt : p.pick D u ∨ (ext D u ∧ ¬ p.near D u) := by
    rw [hold] at off
    split at off
    · exact .inl (by assumption)
    split at off
    · exact .inr (by assumption)
    exact (off (mem_image_of_mem _ a)).elim
  have t : u ∈ D.R := alt.elim (fun q => q.1)
    (fun q => (Stock.replace m u (D.B u) Subset.rfl q.1 ∅ (by simp)).1)
  have not3 : p.c y ≠ 3 := fun l => p.inactive m t ((p.atX _ |>.mp l) ▸ a)
  refine ⟨(show ∀ k : C, ¬ low k → k ≠ 3 → k = 2 by unfold low;decide) _ notLow not3,?_⟩
  rcases alt with s|s
  · exact .inr ⟨⟨u,j,s⟩,fun e => s.2.2.1.2.2.1 (e ▸ a),
      fun e => s.2.2.1.2.2.2.1 (e ▸ a),fun e => p.fixed _ s.2.2.1 (e ▸ a)⟩
  exact .inl ⟨u,j,s.1,s.2,a,off⟩

include m in
theorem wholeLow {k} (b : k ∈ p.need D v) (l : k ≠ 2) : k ∈ whole F p.c D v := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i f
  subst k
  exact by_contra fun n => l (p.loss m b n).1

include m in
theorem noX (z : ¬ ext D v) : 3 ∉ p.need D v := by
  intro b
  have h := (mem_filter.mp (p.wholeLow m b (by decide))).2 x ((p.atX x).mpr rfl)
  obtain ⟨i,a,t⟩ := emptyRow z h
  exact p.inactive m (p.targets b).1 ((mem_singleton.mp (show i ∈ ({x} : Finset X)
    from p.iso ▸ p.h.2.1 _ _ t)) ▸ a)

include m in
theorem purePaid (z : ¬ ext D v) : (p.hold D v ∪ p.need D v).card ≤ w D v := by
  have E := not_nonempty_iff_eq_empty.mp (show ¬ (D.B v).Nonempty from z)
  rw [w,E,card_empty,add_zero]
  by_cases s : p.pick D v
  · have sub : p.need D v ⊆ {0,1} := by
      intro k b
      by_contra n
      have t := (show ∀ k : C, k ∉ ({0,1} : Finset C) → k = 2 ∨ k = 3 by decide) k n
      have e := t.resolve_right fun f => p.noX m z (f ▸ b)
      obtain ⟨y,f,g,_⟩ := s.2.2.1.2.2.2.2.2
      have h := p.high y f
      have j := p.loss m (show p.c y ∈ p.need D v from (h.trans e.symm).symm ▸ b)
        (fun w => by obtain ⟨i,a,d⟩ := emptyRow z w; exact g _ a d)
      rcases j.2 with ⟨u,a,_,d,_⟩|⟨_,d,l,_⟩
      · exact d ⟨v,D.J.symm a,s⟩
      exact f.elim d l
    rw [p.holds s,union_eq_left.mpr sub,s.2.2.1.1]
    exact card_le_two
  rw [hold,if_neg s,if_neg (fun a => z a.1)]
  by_cases r : v ∈ D.R
  swap
  · exact (card_le_card (union_subset Subset.rfl (fun _ b => (r (p.targets b).1).elim))).trans card_image_le
  have a := p.inactive m r
  by_cases small : (D.A v).card ≤ 2
  swap
  · apply le_trans (card_le_card (show (D.A v).image p.c ∪ p.need D v ⊆ univ.erase 3 from ?_))
    · exact le_trans (show (univ.erase (3 : C)).card ≤ 3 by decide) (by omega)
    intro t b
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp b with f|f
    · obtain ⟨i,l,h⟩ := mem_image.mp f
      exact a ((p.atX i).mp h ▸ l)
    exact p.noX m z f
  have need2 (b : 2 ∈ p.need D v) : 2 ∈ (D.A v).image p.c := by
    obtain ⟨l,h⟩ := p.inner
    have hor : horizontal F D v p.pivot := by
      by_contra n
      rw [← l] at b
      rcases (p.loss m b n).2 with ⟨u,j,w,d,i,off⟩|d
      · rw [hold,if_neg (fun g => g.2.1 w),if_pos ⟨w,d⟩] at off
        exact off (mem_image_of_mem _ (mem_filter.mpr ⟨i,.inr h⟩))
      exact d.2.2.2 rfl
    obtain ⟨i,u,t⟩ := emptyRow z hor
    exact mem_image.mpr ⟨i,u,(h i (p.h.2.1 _ _ t)).trans l⟩
  rcases p.price _ small a with t|t
  · apply le_trans (card_le_card (union_subset subset_union_left ?_)) t
    intro k b
    by_cases f : k = 2
    · subst k; exact mem_union_left _ (need2 b)
    have q := p.wholeLow m b f
    simp only [whole,localRows,E,filter_empty,union_empty] at q
    exact mem_union_right _ q
  have sub : p.need D v ⊆ (D.A v).image p.c := by
    intro k b
    by_contra f
    obtain ⟨i,l,q⟩ := t.2.2.2.2.1
    have other (u) (j : D.J.Adj v u) (_ : ext D u) (y) (w : y ∈ D.A u)
        (g : low (p.c y)) : p.c y ∈ (D.A v).image p.c := by
      have d : k ≠ p.c y := by rintro rfl;exact (p.targets b).2 _ j (p.retained w g)
      have ne : k ≠ p.c i := by rintro rfl;exact f (mem_image_of_mem _ l)
      have n : k ≠ 2 := by rintro rfl;exact f t.2.1
      have u : k ≠ 3 := by rintro rfl;exact p.noX m z b
      have h := (show ∀ a b k : C, low a → low b → k ≠ a → k ≠ b → k ≠ 2 → k ≠ 3 → a = b
        by unfold low;decide) _ _ _ g q d ne n u
      exact h.symm ▸ mem_image_of_mem p.c l
    exact s ⟨r,z,t,other⟩
  rw [union_eq_left.mpr sub]
  exact card_image_le
end Twin
end
end Relative.Packets
