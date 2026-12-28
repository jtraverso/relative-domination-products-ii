import Relative.Replace
namespace Relative
open Finset
open scoped Classical
noncomputable section
variable {X Y C : Type} [Fintype C] [DecidableEq C]

abbrev State (X Y : Type) := Finset X × Finset Y
def weightOf (a : State X Y) := a.1.card + a.2.card
namespace System
variable (F : System X Y)

def horizontal (a : State X Y) (x : X) :=
  (∃ i ∈ a.1, F.f i x) ∨ ∃ j ∈ a.2, F.g j x

def test (a : State X Y) (M : Finset X) :=
  (∀ i ∈ a.1, ∃ x, F.f i x ∧ x ≠ i ∧ ¬ (∃ j ∈ a.1.erase i, F.f j x) ∧
    ¬ (∃ j ∈ a.2, F.g j x) ∧ x ∉ M) ∧
  (∀ L ⊆ a.2, L.Nonempty → ∀ K : Finset X, K.card ≤ L.card →
    ∃ x, (∃ j ∈ L, F.g j x) ∧ ¬ (∃ i ∈ a.1 ∪ K, F.f i x) ∧
      ¬ (∃ j ∈ a.2 \ L, F.g j x) ∧ x ∉ M)

def adjacent (p : ℕ) (a b : State X Y) :=
  weightOf a + b.2.card < p ∧ weightOf b + a.2.card < p ∧
  F.test a b.1 ∧ F.test b a.1 ∧
  ((∃ x ∈ b.1, ¬ F.horizontal a x) ∨ ∃ x ∈ a.1, ¬ F.horizontal b x)

def library (color : X → C) (pick : State X Y → Finset C → C)
    (fill : State X Y → Finset C → Finset C) : Table (State X Y) X C where
  valid a := weightOf a < Fintype.card C ∧ F.test a ∅
  compat := F.adjacent (Fintype.card C)
  row a x := x ∈ a.1
  hor := F.horizontal
  col := color
  w := weightOf
  O a := a.1.image color
  spare _ := card_image_le.trans (Nat.le_add_right ..)
  present _ _ h := mem_image_of_mem _ h
  pick := pick
  fill := fill

theorem localOK {p : ℕ} {D : Stock X Y} (m : D.Minimal F p)
    (v : D.H) (r : v ∈ D.R) (M : Finset X)
    (supply : ∀ x ∈ M, ∃ u, D.J.Adj v u ∧ x ∈ D.A u) :
    F.test (D.A v,D.B v) M := by
  constructor
  · intro i hi
    obtain ⟨x,e,g,t,s,b⟩ := Stock.privateReal m v r i hi
    exact ⟨x,e,g,t,s,fun h => b (supply _ h)⟩
  · intro L sub pos K k
    obtain ⟨_,x,e,g,t,b⟩ := Stock.replace m v L sub pos K k
    exact ⟨x,e,g,t,fun h => b (supply _ h)⟩

/-- The common projection theorem for arbitrary finite profile systems.
The premise concerns only selected row sets, pairs of such sets and colors. -/
theorem universal [Nonempty C] (color : X → C) (pick : State X Y → Finset C → C)
    (fill : State X Y → Finset C → Finset C)
    (pass : (F.library color pick fill).Pass)
    (D : Stock X Y) (served : D.Cover F) :
    Fintype.card C * gamma (closed D.J) D.R ≤ D.cost := by
  by_contra fail
  obtain ⟨W,m⟩ := Stock.minimal F (Fintype.card C)
    ⟨D,served,Nat.lt_of_not_ge fail⟩
  letI := W.fin
  let A (v : W.H) : State X Y := (W.A v,W.B v)
  let L := F.library color pick fill
  have va : ∀ v ∈ W.R, L.valid (A v) := fun v hv =>
    ⟨Stock.one m v,F.localOK m v hv ∅ (by simp)⟩
  have edge : ∀ v ∈ W.R, ∀ u ∈ W.R, W.J.Adj v u → L.compat (A v) (A u) := by
    intro v r u s e
    refine ⟨Stock.two m e,Stock.two m (W.J.symm e),
      F.localOK m v r (W.A u) (fun x hx => ⟨u,e,hx⟩),
      F.localOK m u s (W.A v) (fun x hx => ⟨v,W.J.symm e,hx⟩),?_⟩
    rcases Stock.useful m v u r s e with ⟨x,h,b,c⟩|⟨x,h,b,c⟩
    · exact .inl ⟨x,h,fun t => t.elim b c⟩
    · exact .inr ⟨x,h,fun t => t.elim b c⟩
  have supply : ∀ v ∈ W.R, ∀ x, ¬ L.hor (A v) x → ∃ u, W.J.Adj v u ∧ L.row (A u) x := by
    intro v r x miss
    rcases m.bad.1 v r x with b|b|t
    · exact (miss (.inl b)).elim
    · exact (miss (.inr b)).elim
    · exact t
  have h := L.applyTable pass W.J W.R A va edge supply
  change _ ≤ ∑ v, ((W.A v).card + (W.B v).card) at h
  rw [sum_add_distrib] at h
  exact Nat.not_le_of_lt m.bad.2 h

end System
end
end Relative
