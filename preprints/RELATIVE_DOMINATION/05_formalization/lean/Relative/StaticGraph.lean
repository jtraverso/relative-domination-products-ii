import Relative.Static
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
namespace Relative.Static
open Finset
open scoped Classical
noncomputable section
variable {X P C V : Type} (real : X → P) (hit : P → X → Prop)
    (allowed : Finset P → Prop)

/-- A physical selection on a finite graph of columns. -/
def Served (J : SimpleGraph V) (R : Finset V) (A : V → Finset P) :=
  ∀ v ∈ R, ∀ x, (∃ p ∈ A v, hit p x) ∨ ∃ w, J.Adj v w ∧ real x ∈ A w

def Displays (J : SimpleGraph V) (R : Finset V) (A : V → Finset P)
    (f : Finset P → Finset C) :=
  (∀ v ∈ R, (f (A v)).card ≤ (A v).card) ∧
  ∀ v ∈ R, ∀ c, c ∈ f (A v) ∨ ∃ w, J.Adj v w ∧ c ∈ f (A w)

def Global (f : Finset P → Finset C) :=
  ∀ (H : Type) [Fintype H] (J : SimpleGraph H) (R : Finset H) (A : H → Finset P),
    (∀ v, allowed (A v)) → Served real hit J R A → Displays J R A f

theorem transfer {f : Finset P → Finset C} (rule : Rule real hit allowed f) :
    Global real hit allowed f := by
  intro H _ J R A admissible served
  refine ⟨fun v _ => rule.1 _ (admissible v),?_⟩
  intro v hv c
  let L := (univ.filter (J.Adj v)).image A
  have yes : ∀ B ∈ L, allowed B := by
    intro B b
    obtain ⟨u,_,rfl⟩ := mem_image.mp b
    exact admissible u
  have cov : ∀ x, (∃ p ∈ A v, hit p x) ∨ ∃ B ∈ L, real x ∈ B := by
    intro x
    rcases served v hv x with m|⟨u,e,t⟩
    · exact .inl m
    · exact .inr ⟨A u,mem_image_of_mem A (mem_filter.mpr ⟨mem_univ _,e⟩),t⟩
  rcases rule.2 (A v) (admissible v) L yes cov c with p|⟨B,m,t⟩
  · exact .inl p
  obtain ⟨u,z,rfl⟩ := mem_image.mp m
  exact .inr ⟨u,(mem_filter.mp z).2,t⟩

abbrev Pattern (P : Type) := Finset P × Finset (Finset P)
def Feasible (s : Pattern P) :=
  allowed s.1 ∧ (∀ B ∈ s.2, allowed B) ∧
    ∀ x, (∃ p ∈ s.1, hit p x) ∨ ∃ B ∈ s.2, real x ∈ B

abbrev Role (X P : Type) := Option (Finset P × Option X)
abbrev Vertex (X P : Type) := Pattern P × Role X P

/-- A root sees precisely its target leaves. Each leaf has private
singleton suppliers so it can be targeted as well. -/
def Arc (v w : Vertex X P) : Prop :=
  v.1 = w.1 ∧ ((v.2 = none ∧ ∃ B ∈ v.1.2, w.2 = some (B,none)) ∨
    ∃ B ∈ v.1.2, v.2 = some (B,none) ∧ ∃ x, w.2 = some (B,some x))

def graph (X P : Type) : SimpleGraph (Vertex X P) where
  Adj v w := Arc v w ∨ Arc w v
  symm _ _ := Or.symm
  loopless := by
    intro v
    have h : ¬ Arc v v := by
      rintro ⟨_,⟨n,B,_,e⟩|⟨B,_,n,x,e⟩⟩ <;> simp [n] at e
    exact fun t => t.elim h h

variable [Fintype P] [Fintype X]
def targets : Finset (Vertex X P) :=
  univ.filter fun v => Feasible real hit allowed v.1 ∧
    (v.2 = none ∨ ∃ B ∈ v.1.2, v.2 = some (B,none))

def placement (v : Vertex X P) : Finset P :=
  if Feasible real hit allowed v.1 then
    match v.2 with
    | none => v.1.1
    | some (B,none) => if B ∈ v.1.2 then B else ∅
    | some (_,some x) => {real x}
  else ∅

omit [Fintype P] [Fintype X] in
theorem admissible (zero : allowed ∅) (one : ∀ x, allowed {real x}) :
    ∀ v, allowed (placement real hit allowed v) := by
  rintro ⟨s,_|⟨B,_|x⟩⟩ <;> simp only [placement] <;> split
  · exact (by assumption : Feasible real hit allowed s).1
  · exact zero
  · next h =>
      split
      · exact h.2.1 _ (by assumption)
      · exact zero
  · exact zero
  · exact one _
  · exact zero

theorem served :
    Served real hit (graph X P) (targets real hit allowed) (placement real hit allowed) := by
  rintro ⟨s,v⟩ m x
  obtain ⟨h,k⟩ := (mem_filter.mp m).2
  change Feasible real hit allowed s at h
  change v = none ∨ ∃ B ∈ s.2, v = some (B,none) at k
  rcases k with rfl|⟨B,b,rfl⟩
  · rcases h.2.2 x with ⟨p,t,u⟩|⟨B,b,t⟩
    · exact .inl ⟨p,by simpa [placement,h] using t,u⟩
    · exact .inr ⟨(s,some (B,none)),.inl ⟨rfl,.inl ⟨rfl,B,b,rfl⟩⟩,
        by simpa [placement,h,b] using t⟩
  · exact .inr ⟨(s,some (B,some x)),.inl ⟨rfl,.inr ⟨B,b,rfl,x,rfl⟩⟩,
      by simp [placement,h]⟩

omit [Fintype P] [Fintype X] in
theorem rootNeighbors (s : Pattern P) (w : Vertex X P) :
    (graph X P).Adj (s,none) w →
    ∃ B ∈ s.2, w = (s,some (B,none)) := by
  rcases w with ⟨t,v⟩
  rintro (⟨e,⟨_,B,b,z⟩|⟨_,_,z,_⟩⟩|⟨_,⟨_,_,_,z⟩|⟨_,_,_,_,z⟩⟩)
  · change s = t at e
    subst t
    exact ⟨B,b,by simp [show v = some (B,none) from z]⟩
  all_goals cases z

theorem recover (one : ∀ x, allowed {real x}) {f : Finset P → Finset C}
    (display : Displays (graph X P) (targets real hit allowed) (placement real hit allowed) f) :
    Rule real hit allowed f := by
  have root (s : Pattern P) (h : Feasible real hit allowed s) :
      (s,none) ∈ targets real hit allowed := mem_filter.mpr ⟨mem_univ _,h,.inl rfl⟩
  constructor
  · intro A a
    let L := univ.image (fun x => ({real x} : Finset P))
    have good : Feasible real hit allowed (A,L) := by
      refine ⟨a,?_,fun x => .inr ⟨{real x},mem_image_of_mem _ (mem_univ x),mem_singleton_self _⟩⟩
      intro B m
      obtain ⟨x,_,rfl⟩ := mem_image.mp m
      exact one x
    simpa [placement,good] using display.1 _ (root _ good)
  · intro A a L b t c
    have good : Feasible real hit allowed (A,L) := ⟨a,b,t⟩
    rcases display.2 _ (root _ good) c with p|⟨w,e,q⟩
    · exact .inl (by simpa [placement,good] using p)
    obtain ⟨B,m,rfl⟩ := rootNeighbors _ _ e
    change B ∈ L at m
    exact .inr ⟨B,m,by simpa [placement,good,m] using q⟩

/-- Even with arbitrary palettes outside the target, colors seen from
a root are determined by assignments on the target alone. -/
def Uniform (J : SimpleGraph V) (R : Finset V) (A : V → Finset P)
    (q : V → Finset C) :=
  (∀ v ∈ R, (q v).card ≤ (A v).card) ∧
  (∀ v ∈ R, ∀ w ∈ R, A v = A w → q v = q w) ∧
  ∀ v ∈ R, ∀ c, c ∈ q v ∨ ∃ w, J.Adj v w ∧ c ∈ q w

theorem recoverUniform (one : ∀ x, allowed {real x})
    {q : Vertex X P → Finset C}
    (u : Uniform (graph X P) (targets real hit allowed) (placement real hit allowed) q) :
    ∃ f : Finset P → Finset C, Rule real hit allowed f := by
  let L := univ.image (fun x => ({real x} : Finset P))
  let root : Finset P → Vertex X P := fun A => ((A,L),none)
  let f := fun A => q (root A)
  have center (A) (a : allowed A) : Feasible real hit allowed (A,L) := by
    refine ⟨a,?_,fun x => .inr ⟨{real x},mem_image_of_mem _ (mem_univ x),mem_singleton_self _⟩⟩
    intro D d
    obtain ⟨x,_,rfl⟩ := mem_image.mp d
    exact one x
  have same (A B : Finset P) (M : Finset (Finset P)) (h : Feasible real hit allowed (A,M))
      (m : B ∈ M) : q ((A,M),some (B,none)) = f B := by
    have b : allowed B := h.2.1 B m
    have good := center B b
    exact u.2.1 _ (mem_filter.mpr ⟨mem_univ _,h,.inr ⟨B,m,rfl⟩⟩) (root B)
      (mem_filter.mpr ⟨mem_univ _,good,.inl rfl⟩) (by simp [placement,root,good,h,m])
  have mem (A) (a : allowed A) : root A ∈ targets real hit allowed :=
    mem_filter.mpr ⟨mem_univ _,center A a,.inl rfl⟩
  refine ⟨f,?_,?_⟩
  · intro A a
    simpa [f,root,placement,center A a] using u.1 _ (mem A a)
  · intro A a M m t c
    have good : Feasible real hit allowed (A,M) := ⟨a,m,t⟩
    have r : ((A,M),none) ∈ targets real hit allowed :=
      mem_filter.mpr ⟨mem_univ _,good,.inl rfl⟩
    rcases u.2.2 _ r c with p|⟨w,e,d⟩
    · have eq := u.2.1 _ r _ (mem A a) (by simp [root,placement,good,center A a])
      rw [eq] at p;exact .inl p
    obtain ⟨B,b,rfl⟩ := rootNeighbors _ _ e
    exact .inr ⟨B,b,(same A B M good b) ▸ d⟩

theorem globalIff (zero : allowed ∅) (one : ∀ x, allowed {real x}) (f : Finset P → Finset C) :
    Global real hit allowed f ↔ Rule real hit allowed f :=
  ⟨fun h => recover real hit allowed one (h _ _ _ _ (admissible real hit allowed zero one)
    (served real hit allowed)),transfer real hit allowed⟩
end
end Relative.Static
