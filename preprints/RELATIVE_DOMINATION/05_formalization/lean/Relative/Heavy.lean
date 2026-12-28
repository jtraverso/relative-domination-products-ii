import Relative.MidSplit
namespace Relative.Packets
open Finset Saturation Absorb Wheel
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}

/-- Certificates for a two-row class whose color may be lost only by
a donor carrying at least two exterior placements. -/
structure Heavy (F : Frame X) (x : X) where
  h : Valid F
  iso : F.1 x = {x}
  c : X → C
  hi : c x = 3
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  guard : ∀ i, low (c i) → Full c (c i) (F.1 i)
  target : C → X
  privateLow : ∀ k, low k → c (target k) = k ∧ inside F c (target k)
  apart : ∀ s ∈ F.2, x ∈ s → ∀ k, low k → target k ∉ s
  ban : ∀ s ∈ F.2, (∀ y, low (c y) → y ∈ s) → False
  separate : ∀ i, c i = 2 → ∀ j, low (c j) → j ∉ F.1 i
  a : X
  b : X
  pair : a ≠ b ∧ c a = 2 ∧ c b = 2
  price : ∀ S : Finset X, S.card ≤ 2 → x ∉ S →
    (S.image c ∪ colors c (S.image F.1)).card ≤ S.card

namespace Heavy
variable (p : Heavy F x) (D : Stock X (Finset X))
def loaded (u : D.H) := 2 ≤ (D.B u).card ∧ (D.A u).Nonempty
def beside (v : D.H) := ∃ u, D.J.Adj v u ∧ loaded D u
def changeAt (v : D.H) := v ∈ D.R ∧ beside D v ∧ 3 ∈ (D.A v).image p.c
def hold (v : D.H) : Finset C :=
  if ext D v then
    if loaded D v then ((D.A v).filter fun i => low (p.c i)).image p.c
    else ((D.A v).image p.c).erase 3
  else if p.changeAt D v then {2}
  else if v ∈ D.R ∧ (D.A v).card = 3 then ((D.A v).image p.c).erase 3
  else (D.A v).image p.c
def leaf (v : D.H) := ext D v ∧ w D v = 2 ∧ p.hold D v = ∅
def need := @wants D.H D.fin D.J D.R (p.hold D)
def quiet (v : D.H) := ∀ u, D.J.Adj v u →
  ¬ (p.leaf D v ∧ ext D u) ∧ ¬ (p.leaf D u ∧ ext D v)
variable {D} {v u : D.H} (m : D.Minimal (sys F p.h) 4)

theorem targets {k} (b : k ∈ p.need D v) : v ∈ D.R ∧ ∀ u, D.J.Adj v u → k ∉ p.hold D u := by
  letI := D.fin
  exact (mem_filter.mp b).2

theorem holdCost (v : D.H) : (p.hold D v).card ≤ w D v := by
  unfold hold w
  split
  · split
    · exact card_image_le.trans ((card_filter_le ..).trans (Nat.le_add_right ..))
    exact (card_erase_le ..).trans (card_image_le.trans (Nat.le_add_right ..))
  split
  · rename_i c
    obtain ⟨y,f,_⟩ := mem_image.mp c.2.2
    rw [card_singleton]
    exact (card_pos.mpr (show (D.A v).Nonempty from ⟨y,f⟩)).trans_le (Nat.le_add_right ..)
  split
  · exact (card_erase_le ..).trans (card_image_le.trans (Nat.le_add_right ..))
  exact card_image_le.trans (Nat.le_add_right ..)

include m in
theorem nextTo (d : D.J.Adj v u) (l : loaded D u) :
    ¬ ext D v ∧ (D.A v).card ≤ 1 ∧ (D.A u).card ≤ 1 ∧
      ∀ t, D.J.Adj v t → ext D t → ((D.A v).Nonempty ∨ loaded D t) → u = t := by
  have f := Stock.two m d
  have g := Stock.two m (D.J.symm d)
  have h := card_pos.mpr l.2
  have b := l.1
  refine ⟨fun e => by have := card_pos.mpr e;omega,by omega,by omega,?_⟩
  intro t a e fl
  by_contra n
  have j := card_pos.mpr e
  have cut := Stock.cut m v {v,u,t} (by
    intro y s
    simp at s
    rcases s with rfl|rfl|rfl
    · exact self _ _
    · exact .inr d
    exact .inr a)
  simp [Stock.count,d.ne,a.ne,n] at cut
  rcases fl with f|f
  · have := card_pos.mpr f;omega
  have := f.1;omega

include m in
theorem inactive (g : v ∈ D.R) : x ∉ D.A v := by
  intro a
  obtain ⟨i,t,n,_⟩ := Stock.privateReal m v g x a
  exact n (mem_singleton.mp (p.iso ▸ (show i ∈ F.1 x from t)))

include m in
theorem changed (s : p.changeAt D v) : ¬ ext D v ∧ (D.A v).image p.c = {3} ∧
    p.hold D v = {2} := by
  obtain ⟨u,d,h⟩ := s.2.1
  obtain ⟨z,l,_⟩ := p.nextTo m d h
  exact ⟨z,eq_of_subset_of_card_le (singleton_subset_iff.mpr s.2.2)
    (by rw [card_singleton];exact card_image_le.trans l) |>.symm,by rw [hold,if_neg z,if_pos s]⟩

include m in
theorem drop {y} (a : y ∈ D.A u) (d : p.c y ∉ p.hold D u) :
    y ≠ x ∧ (p.c y = 3 ∨ (p.c y = 2 ∧ loaded D u)) ∧
      (ext D u ∨ p.changeAt D u ∨ (D.A u).card = 3) := by
  have i := mem_image_of_mem p.c a
  rw [hold] at d
  split at d
  · rename_i e
    have r := (Stock.replace m u (D.B u) Subset.rfl e ∅ (by simp)).1
    refine ⟨fun t => p.inactive m r (t ▸ a),?_,.inl e⟩
    split at d
    · rename_i l
      have n : ¬ low (p.c y) := fun f => d (mem_image_of_mem _ (mem_filter.mpr ⟨a,f⟩))
      exact ((show ∀ k : C, ¬ low k → k = 3 ∨ k = 2 by unfold low;decide) _ n).imp_right fun t => ⟨t,l⟩
    exact .inl (by_contra fun n => d (mem_erase.mpr ⟨n,i⟩))
  split at d
  · rename_i s
    exact ⟨fun t => p.inactive m s.1 (t ▸ a),.inl (mem_singleton.mp ((p.changed m s).2.1 ▸ i : p.c y ∈ ({3} : Finset C))),.inr (.inl s)⟩
  split at d
  · rename_i s
    exact ⟨fun t => p.inactive m s.1 (t ▸ a),.inl (by_contra fun n => d (mem_erase.mpr ⟨n,i⟩)),.inr (.inr s.2)⟩
  exact (d i).elim

include m in
theorem source {k} (b : k ∈ p.need D v) {y} (f : p.c y = k)
    (n : ¬ horizontal F D v y) : ∃ u, D.J.Adj v u ∧ y ∈ D.A u ∧ p.c y ∉ p.hold D u := by
  obtain ⟨r,d⟩ := p.targets b
  rcases m.bad.1 v r y with ⟨i,a,t⟩|⟨s,a,t⟩|⟨u,e,a⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem F.1 a),t⟩).elim
  · exact (n ⟨_,mem_union_right _ (mem_filter.mpr ⟨a,t.1⟩),t.2⟩).elim
  exact ⟨u,e,a,f.symm ▸ d u e⟩

include m in
theorem service {k} (b : k ∈ p.need D v) {y} (f : p.c y = k)
    (g : low k ∨ y = x) : horizontal F D v y := by
  by_contra n
  obtain ⟨_,_,a,d⟩ := p.source m b f n
  obtain ⟨t,r,_⟩ := p.drop m a d
  have l := g.resolve_right t
  subst k
  exact (show ∀ k : C, low k → k ≠ 3 ∧ k ≠ 2 by unfold low;decide) _ l |>.elim
    fun j i => r.elim j (fun z => i z.1)
end Heavy
end
end Relative.Packets
