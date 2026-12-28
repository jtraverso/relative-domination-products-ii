import Relative.Basic
namespace Relative.Static
open Finset
open scoped Classical
variable {X P C : Type*} [Fintype C]
/-- The allowed masks can be any family containing empty and real singleton masks.
The finite set L lists the leaf masks in a star around the central mask A. -/
def Rule (real : X → P) (hit : P → X → Prop) (allowed : Finset P → Prop)
    (f : Finset P → Finset C) : Prop :=
  (∀ A, allowed A → (f A).card ≤ A.card) ∧
  ∀ A, allowed A → ∀ L : Finset (Finset P), (∀ B ∈ L, allowed B) →
    (∀ x, (∃ p ∈ A, hit p x) ∨ ∃ B ∈ L, real x ∈ B) →
    ∀ c, c ∈ f A ∨ ∃ B ∈ L, c ∈ f B

def Force (real : X → P) (hit : P → X → Prop) (anchor : C → X → Prop)
    (A : Finset P) (c : C) : Prop :=
  (∃ x, anchor c x ∧ real x ∈ A) ∨ (∀ x, anchor c x → ∃ p ∈ A, hit p x)

noncomputable def forced (real : X → P) (hit : P → X → Prop)
    (anchor : C → X → Prop) (A : Finset P) :=
  univ.filter (Force real hit anchor A)

def Anchors (real : X → P) (hit : P → X → Prop) (allowed : Finset P → Prop)
    (anchor : C → X → Prop) : Prop :=
  (∀ c, ∃ x, anchor c x) ∧ (∀ c d x, anchor c x → anchor d x → c = d) ∧
  ∀ A, allowed A → (forced real hit anchor A).card ≤ A.card

theorem characterization [Fintype P] (real : X → P) (hit : P → X → Prop)
    (allowed : Finset P → Prop) (zero : allowed ∅) (one : ∀ x, allowed {real x}) :
    (∃ f : Finset P → Finset C, Rule real hit allowed f) ↔
    ∃ anchor : C → X → Prop, Anchors real hit allowed anchor := by
  classical
  constructor
  · rintro ⟨f,cap,rule⟩
    let K (c : C) (x : X) := ∀ A, allowed A → real x ∈ A → c ∈ f A
    have sub (A : Finset P) (ha : allowed A) : forced real hit K A ⊆ f A := by
      intro c hc
      rcases (mem_filter.mp hc).2 with ⟨x,k,m⟩|hor
      · exact k A ha m
      let L := univ.powerset.filter fun B : Finset P => allowed B ∧ c ∉ f B
      have cov (x : X) : (∃ p ∈ A, hit p x) ∨ ∃ B ∈ L, real x ∈ B := by
        by_cases h : K c x
        · exact .inl (hor x h)
        · unfold K at h
          push Not at h
          obtain ⟨B,b,r,n⟩ := h
          exact .inr ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),b,n⟩,r⟩
      rcases rule A ha L (fun _ t => (mem_filter.mp t).2.1) cov c with q|⟨B,b,m⟩
      · exact q
      · exact ((mem_filter.mp b).2.2 m).elim
    refine ⟨K,?_,?_,fun A h => (card_le_card (sub A h)).trans (cap A h)⟩
    · intro c
      by_contra n
      have h : c ∈ f ∅ := sub _ zero (mem_filter.mpr
        ⟨mem_univ _,Or.inr fun x k => (n ⟨x,k⟩).elim⟩)
      have pos := card_pos.mpr (show (f ∅).Nonempty from ⟨c,h⟩)
      have z := cap _ zero
      simp at z
      simp [z] at h
    · intro c d x k l
      exact card_le_one.mp ((cap _ (one x)).trans_eq (card_singleton _)) _ (k _
        (one x) (mem_singleton_self _)) _ (l _ (one x) (mem_singleton_self _))
  · rintro ⟨K,_,_,cap⟩
    refine ⟨forced real hit K,cap,?_⟩
    intro A _ L _ cov c
    by_cases h : ∀ x, K c x → ∃ p ∈ A, hit p x
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
    · push Not at h
      obtain ⟨x,t,n⟩ := h
      obtain ⟨B,b,m⟩ := (cov x).resolve_left (by simpa using n)
      exact Or.inr ⟨B,b,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨x,t,m⟩⟩⟩
end Relative.Static
