import Relative.DuoSound
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}

def low (k : C) := k = 0 ∨ k = 1
def criticalPair (F : Frame X) (c : X → C) (s : Finset X) :=
  s.card = 2 ∧ (∃ i ∈ s, c i = 2) ∧
    (∀ i ∈ s, c i ≠ 3 ∧ (c i = 2 → ¬ Full c 2 (F.1 i))) ∧
    (∃ y, c y = 2 ∧ ∀ i ∈ s, y ∉ F.1 i)

structure Flex (F : Frame X) (x : X) where
  h : Valid F
  iso : F.1 x = {x}
  c : X → C
  high : c x = 2 ∨ c x = 3
  reserve : c x = 3 → ∀ i, c i = 3 → i = x
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  guard : ∀ k, k ≠ c x →
    (∃ i, c i = k ∧ inside F c i ∧ Full c k (F.1 i)) ∨
    (∀ i, c i = k → Full c k (F.1 i))
  top : c x = 2 → ∃ i, c i = 3 ∧ inside F c i ∧ Full c 3 (F.1 i)
  pure : ∀ s : Finset X, s.card ≤ 2 → x ∉ s → ¬ criticalPair F c s →
    (s.image c ∪ colors c (s.image F.1)).card ≤ s.card
  z : X
  key : c z = 2 ∧ (z = x ∨ Full c 2 (F.1 z))
  taboo : ∀ s ∈ F.2, z ∈ s → ¬ Full c 3 s
  separate : ∀ i, low (c i) → z ∉ F.1 i ∧ ∀ y, c y = 3 → y ∉ F.1 i

def exposed (F : Frame X) (c : X → C) (guard : X → C → Prop) (watch : X → Prop) (s : Finset X) :=
  s.card = 2 ∧ (∃ i ∈ s, c i = 2 ∨ c i = 3) ∧
    (∀ i ∈ s, ¬ watch i ∧ (c i = 2 → ¬ guard i 2)) ∧
    (∃ y, c y = 2 ∧ ∀ i ∈ s, y ∉ F.1 i)

structure ReserveKit (F : Frame X) (x : X) where
  h : Valid F
  iso : F.1 x = {x}
  c : X → C
  high : c x = 2 ∨ c x = 3
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  secure : X → C → Prop
  valid : ∀ i, secure i (c i) → safe F c i
  guard : ∀ k, k ≠ c x →
    (∃ i, c i = k ∧ inside F c i ∧ secure i k) ∨
    (∀ i, c i = k → secure i k)
  top : c x = 2 → ∃ i, c i = 3 ∧ inside F c i ∧ secure i 3
  watch : X → Prop
  watched : ∀ y, watch y → c y = 3
  complete : c x = 2 → ∀ y, c y = 3 → watch y
  pure : ∀ s : Finset X, s.card ≤ 2 → x ∉ s → ¬ exposed F c secure watch s →
    (s.image c ∪ colors c (s.image F.1)).card ≤ s.card
  marker : X → Prop
  key : ∀ y, marker y → c y = 2 ∧ (y = x ∨ (secure y (c y) ∧ c y ≠ c x))
  taboo : ∀ s ∈ F.2, (∀ y, marker y → y ∈ s) → ¬ ∀ y, watch y → y ∈ s
  separate : ∀ i, low (c i) → (∀ y, marker y → y ∉ F.1 i) ∧ ∀ y, watch y → y ∉ F.1 i

def Flex.kit (p : Flex F x) : ReserveKit F x where
  h := p.h
  iso := p.iso
  c := p.c
  high := p.high
  supply := p.supply
  secure := fun i k => Full p.c k (F.1 i)
  valid := fun _ a => .inr a
  guard := p.guard
  top := p.top
  watch := fun y => p.c y = 3
  watched := fun _ a => a
  complete := fun _ _ a => a
  pure := by
    intro s sm off good
    apply p.pure s sm off
    rintro ⟨h,⟨i,a,b⟩,f⟩
    exact good ⟨h,⟨i,a,.inl b⟩,f⟩
  marker := fun y => y = p.z
  key := by
    rintro y rfl
    refine ⟨p.key.1,?_⟩
    by_cases d : p.z = x
    · exact .inl d
    have f := p.key.2.resolve_left d
    refine .inr ⟨by rw [p.key.1];exact f,?_⟩
    intro e
    have a := p.h.2.1 _ _ (f x (e.symm.trans p.key.1))
    rw [p.iso,mem_singleton] at a
    exact d a
  taboo := fun s a b => p.taboo s a (b _ rfl)
  separate := by
    intro i a
    obtain ⟨b,c⟩ := p.separate i a
    exact ⟨fun y e => e.symm ▸ b,c⟩

namespace ReserveKit
variable (p : ReserveKit F x) (D : Stock X (Finset X))

def mark (v : D.H) := v ∈ D.R ∧ ¬ ext D v ∧ exposed F p.c p.secure p.watch (D.A v)
structure Choice (p : ReserveKit F x) (D : Stock X (Finset X)) where
  pick : D.H → Prop
  sub : ∀ v, pick v → p.mark D v
  other : ∀ v, p.mark D v → ¬ pick v → p.c x = 3 ∧ ∃ u, D.J.Adj v u ∧ pick u
  sep : p.c x = 3 → ∀ v, pick v → ∀ u, D.J.Adj v u → ¬ pick u

theorem choose : Nonempty (Choice p D) := by
  letI := D.fin
  by_cases d : p.c x = 3
  swap
  · exact ⟨⟨p.mark D,fun _ a => a,fun _ a b => (b a).elim,fun a => (d a).elim⟩⟩
  obtain ⟨I,t,q,r⟩ := Binary.independent D.J (D.R.filter (p.mark D))
  refine ⟨⟨fun v => v ∈ I, fun _ a => (mem_filter.mp (t a)).2,?_,?_⟩⟩
  · intro v a b
    obtain ⟨u,m,f⟩ := r v (mem_filter.mpr ⟨a.1,a⟩)
    exact ⟨d,u,D.J.symm (f.resolve_left (fun e => b (e ▸ m))),m⟩
  exact fun _ v a u e b => q v a u b e

variable {p D}
namespace Choice
variable (P : Choice p D)

def near (v : D.H) := ∃ u, D.J.Adj v u ∧ P.pick u
def save (v : D.H) (y : X) := p.secure y (p.c y) ∨ (P.near v ∧ p.c y = 2)
def trim (D : Stock X (Finset X)) (v : D.H) :=
  v ∈ D.R ∧ (D.A v).card = 3
def hold (v : D.H) : Finset C :=
  if ext D v then ((D.A v).filter (P.save v)).image p.c
  else if P.pick v then {0,1} else if trim D v then ((D.A v).image p.c).erase (p.c x) else (D.A v).image p.c
def leaf (v : D.H) := ext D v ∧ w D v = 2 ∧ P.hold v = ∅
def need := @wants D.H D.fin D.J D.R P.hold
def quiet (v : D.H) := ∀ u, D.J.Adj v u → ¬ (P.leaf v ∧ ext D u) ∧ ¬ (P.leaf u ∧ ext D v)
variable {v u : D.H}

theorem holds (s : P.pick v) : P.hold v = {0,1} := by rw [hold,if_neg (P.sub v s).2.1,if_pos s]
theorem targets {k} (b : k ∈ P.need v) : v ∈ D.R ∧ ∀ u, D.J.Adj v u → k ∉ P.hold u := by
  letI := D.fin
  exact (mem_filter.mp b).2

theorem restrict (a : P.near v) : P.need v ⊆ {2,3} := by
  obtain ⟨u,e,s⟩ := a
  intro k b
  have d := (P.targets b).2 _ e
  rw [P.holds s] at d
  exact (show ∀ k : C, k ∉ ({0,1} : Finset C) → k ∈ ({2,3} : Finset C) by decide) k d

theorem holdCost (v : D.H) : (P.hold v).card ≤ w D v := by
  unfold hold
  split
  · exact card_image_le.trans ((card_filter_le ..).trans (Nat.le_add_right ..))
  split
  · rename_i s
    unfold w
    rw [(P.sub _ s).2.2.1]
    exact card_le_two.trans (Nat.le_add_right ..)
  split
  · exact (card_le_card (erase_subset ..)).trans (card_image_le.trans (Nat.le_add_right ..))
  exact card_image_le.trans (Nat.le_add_right ..)
end Choice
end ReserveKit

end
end Relative.Packets
