import Relative.RingData
namespace Relative.Packets.Wheel
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} (p : Wheel F x)
variable (D : Stock X (Finset X))

def special (v : D.H) := ¬ ext D v ∧ D.A v = {p.r 2,p.r 3}
def near (v : D.H) := ∃ u, D.J.Adj v u ∧ p.special D u
def save (v : D.H) (y : X) := Full p.c (p.c y) (F.1 y) ∨ (p.near D v ∧ y = p.r 7)
def hold (v : D.H) : Finset C :=
  if ext D v then ((D.A v).filter (p.save D v)).image p.c
  else if p.special D v then {0,1} else (D.A v).image p.c
def leaf (v : D.H) := ext D v ∧ w D v = 2 ∧ p.hold D v = ∅
def need (v : D.H) := @wants D.H D.fin D.J D.R (p.hold D) v
def quiet (v : D.H) := ∀ u, D.J.Adj v u → ¬ (p.leaf D v ∧ ext D u) ∧
  ¬ (p.leaf D u ∧ ext D v)

variable {D} {v u : D.H}
theorem holds (s : p.special D v) : p.hold D v = {0,1} := by rw [hold,if_neg s.1,if_pos s]
theorem atPair {y} (s : p.special D v) (a : y ∈ D.A v) :
    y = p.r 2 ∨ y = p.r 3 := by simpa only [s.2,mem_insert,mem_singleton] using a

theorem fullKept {y} (a : y ∈ D.A v) (g : Full p.c (p.c y) (F.1 y)) :
    p.c y ∈ p.hold D v := by
  unfold hold
  split
  · exact mem_image.mpr ⟨y,mem_filter.mpr ⟨a,.inl g⟩,rfl⟩
  split
  · rename_i s
    rcases p.atPair s a with rfl|rfl
    · rw [atRow];decide
    have b := g (p.r 7) (by rw [atRow,atRow];rfl)
    exact (absurd ((p.mat _ _).mp b) (by change false ≠ true;decide))
  exact mem_image_of_mem _ a

theorem seven (a : p.r 7 ∈ D.A v) (g : ext D v → p.near D v) : 2 ∈ p.hold D v := by
  have t : p.c (p.r 7) = 2 := p.atRow _
  unfold hold
  split
  · rename_i d
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨a,.inr ⟨g d,rfl⟩⟩,t⟩
  split
  · rename_i s
    rcases p.atPair s a with b|b <;> exact (absurd (p.inj b) (by decide))
  exact mem_image.mpr ⟨_,a,t⟩

theorem holdCost (D : Stock X (Finset X)) (v : D.H) : (p.hold D v).card ≤ w D v := by
  unfold hold
  split
  · exact card_image_le.trans ((card_filter_le ..).trans (Nat.le_add_right ..))
  split
  · rename_i s
    have ne : p.r 2 ≠ p.r 3 := fun e => absurd (p.inj e) (by decide)
    unfold w
    rw [s.2,card_pair ne]
    exact card_le_two.trans (Nat.le_add_right ..)
  exact card_image_le.trans (Nat.le_add_right ..)

theorem targets {k} (b : k ∈ p.need D v) : v ∈ D.R ∧
    ∀ u, D.J.Adj v u → k ∉ p.hold D u := by
  letI := D.fin
  exact (mem_filter.mp b).2

theorem restrict (a : p.near D v) : p.need D v ⊆ {2,3} := by
  obtain ⟨u,e,s⟩ := a
  intro k b
  have d := (p.targets b).2 _ e
  rw [p.holds s] at d
  exact (show ∀ k : C, k ∉ ({0,1} : Finset C) → k ∈ ({2,3} : Finset C) by decide) k d

def horizontal (F : Frame X) (D : Stock X (Finset X)) (v : D.H) (y : X) :=
  ∃ s ∈ localRows F D v, y ∈ s

variable (m : D.Minimal (sys F p.h.sat.1) 4)
include m in
theorem source {k} (b : k ∈ p.need D v) {y} (_g : p.c y = k)
    (n : ¬ horizontal F D v y) : ∃ u, D.J.Adj v u ∧ y ∈ D.A u ∧ k ∉ p.hold D u := by
  obtain ⟨r,d⟩ := p.targets b
  rcases m.bad.1 v r y with ⟨i,a,t⟩|⟨s,a,t⟩|⟨u,j,a⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem F.1 a),t⟩).elim
  · exact (n ⟨_,mem_union_right _ (mem_filter.mpr ⟨a,t.1⟩),t.2⟩).elim
  exact ⟨u,j,a,d u j⟩

include m in
theorem fixedRow {y} (b : p.c y ∈ p.need D v) (f : Full p.c (p.c y) (F.1 y)) :
    horizontal F D v y := by
  by_contra n
  obtain ⟨_,_,a,d⟩ := p.source m b rfl n
  exact d (p.fullKept a f)

end
end Relative.Packets.Wheel
