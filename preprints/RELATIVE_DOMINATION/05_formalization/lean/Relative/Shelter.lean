import Relative.HeavyMixed
namespace Relative.Packets
open Finset Saturation Absorb Wheel
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}


def unusual (F : Frame X) (c : X → C) (a b : X) (S : Finset X) :=
  S.card = 2 ∧ 2 ∈ S.image c ∧ 1 ∈ S.image c ∧ 0 ∉ S.image c ∧
    a ∉ S ∧ b ∉ S ∧ ∃ y, c y = 2 ∧ ∀ i ∈ S, y ∉ F.1 i

structure Shelter (F : Frame X) (x : X) where
  h : Valid F
  iso : F.1 x = {x}
  c : X → C
  atX : ∀ i, c i = 3 ↔ i = x
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  guard : ∀ i, low (c i) → Full c (c i) (F.1 i)
  a : X
  b : X
  pair : a ≠ b ∧ c a = 2 ∧ c b = 2
  apart : ∀ s ∈ F.2, x ∈ s → a ∈ s → b ∉ s
  left : X
  right : X
  marks : c left = 0 ∧ c right = 1
  ban : ∀ s ∈ F.2, x ∈ s → left ∉ s ∧ right ∉ s
  block : ∀ s ∈ F.2, left ∈ s → (∀ y, c y = 1 → y ∈ s) → False
  gap : ∀ i, c i = 0 → ∃ y z, y ≠ z ∧ c y = 2 ∧ c z = 2 ∧ y ∉ F.1 i ∧ z ∉ F.1 i
  far : ∀ i, i = a ∨ i = b → left ∉ F.1 i ∧ ∀ y, c y = 1 → y ∉ F.1 i
  only : ∀ i, right ∈ F.1 i → c i = 1 ∧ left ∉ F.1 i
  price : ∀ S : Finset X, S.card ≤ 2 → x ∉ S →
    (S.image c ∪ colors c (S.image F.1)).card ≤ S.card ∨ unusual F c a b S

namespace Shelter
open Heavy
variable (p : Shelter F x) (D : Stock X (Finset X))
def sent (v : D.H) := ∃ u, D.J.Adj v u ∧ 0 ∈ (D.A u).image p.c
def fixed (v : D.H) := ∃ i ∈ D.A v, i = p.a ∨ i = p.b
def mark (v : D.H) := v ∈ D.R ∧ ¬ ext D v ∧ unusual F p.c p.a p.b (D.A v) ∧ ¬ p.sent D v
structure Choice (p : Shelter F x) (D : Stock X (Finset X)) where
  pick : D.H → Prop
  sub : ∀ v, pick v → p.mark D v
  other : ∀ v, p.mark D v → ¬ pick v → ∃ u, D.J.Adj v u ∧ pick u
  sep : ∀ v, pick v → ∀ u, D.J.Adj v u → ¬ pick u

theorem choose : Nonempty (Choice p D) := by
  letI := D.fin
  obtain ⟨I,t,q,r⟩ := Binary.independent D.J (D.R.filter (p.mark D))
  refine ⟨⟨fun v => v ∈ I, fun _ a => (mem_filter.mp (t a)).2,?_,?_⟩⟩
  · intro v a b
    obtain ⟨u,m,f⟩ := r v (mem_filter.mpr ⟨a.1,a⟩)
    exact ⟨u,D.J.symm (f.resolve_left (fun e => b (e ▸ m))),m⟩
  exact fun v a u e b => q v a u b e

variable {p D}
namespace Choice
variable (P : Choice p D)

def near (v : D.H) := ∃ u, D.J.Adj v u ∧ P.pick u

def hold (v : D.H) : Finset C :=
  if P.pick v then {0,1}
  else if ext D v ∧ (loaded D v ∨ (¬ P.near v ∧ ¬ p.sent D v ∧ ¬ p.fixed D v))
       then ((D.A v).image p.c).erase 2 else (D.A v).image p.c
def leaf (v : D.H) := ext D v ∧ w D v = 2 ∧ P.hold v = ∅
def need := @wants D.H D.fin D.J D.R (P.hold)
def quiet (v : D.H) := ∀ u, D.J.Adj v u →
  ¬ (P.leaf v ∧ ext D u) ∧ ¬ (P.leaf u ∧ ext D v)
variable {v u : D.H} (m : D.Minimal (sys F p.h) 4)

theorem targets {k} (b : k ∈ P.need v) : v ∈ D.R ∧ ∀ u, D.J.Adj v u → k ∉ P.hold u := by
  letI := D.fin
  exact (mem_filter.mp b).2


theorem holdCost (v : D.H) : (P.hold v).card ≤ w D v := by
  unfold hold w
  split
  · rename_i s
    rw [(P.sub _ s).2.2.1.1]
    exact card_le_two.trans (Nat.le_add_right ..)
  split
  · exact (card_erase_le ..).trans (card_image_le.trans (Nat.le_add_right ..))
  exact card_image_le.trans (Nat.le_add_right ..)

theorem subHold (g : ext D v) : P.hold v ⊆ (D.A v).image p.c := by
  rw [hold,if_neg (fun q => (P.sub _ q).2.1 g)]
  split
  · exact erase_subset ..
  exact Subset.rfl

theorem restrict (a : P.near v) : P.need v ⊆ {2,3} := by
  obtain ⟨u,e,h⟩ := a
  intro k b
  have r := (P.targets b).2 u e
  rw [hold,if_pos h] at r
  exact (show ∀ j : C, j ∉ ({0,1} : Finset C) → j ∈ ({2,3} : Finset C) by decide) k r

theorem unsent (b : 0 ∈ P.need v) : ¬ p.sent D v := by
  rintro ⟨u,e,h⟩
  apply (P.targets b).2 u e
  unfold hold
  split
  · decide
  split
  · exact mem_erase.mpr ⟨by decide,h⟩
  exact h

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
theorem source {k} (b : k ∈ P.need v) {y} (f : p.c y = k)
    (n : ¬ horizontal F D v y) : ∃ u, D.J.Adj v u ∧ y ∈ D.A u ∧ p.c y ∉ P.hold u := by
  obtain ⟨r,d⟩ := P.targets b
  rcases m.bad.1 v r y with ⟨i,a,t⟩|⟨s,a,t⟩|⟨u,e,a⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem F.1 a),t⟩).elim
  · exact (n ⟨_,mem_union_right _ (mem_filter.mpr ⟨a,t.1⟩),t.2⟩).elim
  exact ⟨u,e,a,f.symm ▸ d u e⟩


theorem loss {y} (a : y ∈ D.A u) (d : p.c y ∉ P.hold u) :
    p.c y = 2 ∨ p.c y = 3 := by
  rw [hold] at d
  split at d
  · exact (show ∀ k : C, k ∉ ({0,1} : Finset C) → k = 2 ∨ k = 3 by decide) _ d
  split at d
  · exact .inl (by_contra fun f => d (mem_erase.mpr ⟨f,mem_image_of_mem _ a⟩))
  exact (d (mem_image_of_mem _ a)).elim

include m in
theorem lost {y} (a : y ∈ D.A u) (d : p.c y ∉ P.hold u) :
    p.c y = 2 ∧ (loaded D u ∨ (¬ p.sent D u ∧ y ≠ p.a ∧ y ≠ p.b ∧
      (P.pick u ∨ (ext D u ∧ ¬ P.near u)))) := by
  have g := P.loss a d
  have no (t : u ∈ D.R) := g.resolve_right (fun f => inactive (p:=p) m t ((p.atX _).mp f ▸ a))
  rw [hold] at d
  split at d
  · rename_i q
    obtain ⟨r,_,h,n⟩ := P.sub _ q
    exact ⟨no r,.inr ⟨n,fun e => h.2.2.2.2.1 (e ▸ a),fun e => h.2.2.2.2.2.1 (e ▸ a),.inl q⟩⟩
  split at d
  · rename_i z
    obtain ⟨e,l⟩ := z
    refine ⟨no (Stock.replace m u (D.B u) Subset.rfl e ∅ (by simp)).1,l.imp_right ?_⟩
    exact fun f => ⟨f.2.1,fun t => f.2.2 ⟨_,a,.inl t⟩,fun t => f.2.2 ⟨_,a,.inr t⟩,.inr ⟨e,f.1⟩⟩
  exact (d (mem_image_of_mem _ a)).elim

include m in
theorem wholeLow {k} (b : k ∈ P.need v) (l : k ≠ 2) : k ∈ whole F p.c D v := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i f
  by_contra n
  obtain ⟨_,_,a,d⟩ := P.source m b f n
  exact l (f.symm.trans (P.lost m a d).1)

include m in
theorem noX (z : ¬ ext D v) : 3 ∉ P.need v := by
  intro b
  have h := (mem_filter.mp (P.wholeLow m b (by decide))).2 x ((p.atX x).mpr rfl)
  obtain ⟨i,a,t⟩ := emptyRow z h
  exact inactive (p:=p) m (P.targets b).1 ((mem_singleton.mp (show i ∈ ({x} : Finset X)
    from p.iso ▸ p.h.2.1 _ _ t)) ▸ a)

theorem wholeCost (D : Stock X (Finset X)) (v : D.H) :
    (whole F p.c D v).card ≤ w D v := by
  choose s lib full using p.supply
  obtain ⟨a,b⟩ := Packets.entries p.h D v
  exact (budget (c := p.c) p.h.2.2.2 _ a _ (fun _ r => (mem_filter.mp r).2)
    s lib full).trans b

end Choice
end Shelter
end
end Relative.Packets
