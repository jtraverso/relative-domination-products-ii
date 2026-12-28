import Relative.InnerEight
import Relative.LastSwap
namespace Relative.Eight
open Finset Three Saturation ShapeTree
def lastColor : Labels 8 := v 0 0 0 0 1 2 1 2

theorem facts : (∀ i, lastColor i = 0 → graph 5 0 i = true) ∧
    (∀ i, lastColor i ≠ 0 → ∀ j, lastColor j = lastColor i → graph 5 i j = true) ∧
    (∀ i, lastColor i = 0 → ∀ k : C, k ≠ 0 → ∃ y, lastColor y = k ∧ graph 5 i y = false) ∧
    (∀ i, lastColor i = 2 → graph 5 i 6 = false) ∧
    (∀ k : C, k ≠ 0 → ∃ z : V, lastColor z = 0 ∧
      (∀ y, lastColor y = 0 → graph 5 z y = true) ∧
      ∀ i, lastColor i ≠ 0 → graph 5 i z = true → lastColor i = k ∧ i ≠ 6) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem lastData (h : Valid F) (e : V ≃ T F x) (eq : entries F e = graph 5) :
    LastSwap.Data F (T F x) (label e lastColor) (e 6).val := by
  have spec (i j) : graph 5 i j = true ↔ (e j).val ∈ F.1 (e i).val := by
    rw [← eq,entries,decide_eq_true_eq]
  obtain ⟨a,b,d,t,g⟩ := facts
  constructor
  · constructor
    · refine ⟨_,h.2.2.1 (e 0).val,?_⟩
      intro i u
      obtain ⟨i,rfl⟩ := allRows e i u
      rw [labelAt,← spec];exact a i
    · exact ⟨_,(e 0).property,(labelAt e lastColor 0).trans (by decide)⟩
    · intro i u q j w
      obtain ⟨i,rfl⟩ := allRows e i u
      obtain ⟨j,rfl⟩ := allRows e j w
      rw [labelAt] at q
      rw [labelAt,labelAt,← spec];exact b i q j
    intro i u
    obtain ⟨i,rfl⟩ := allRows e i u
    rw [labelAt]
    intro q k ne
    obtain ⟨j,w,l⟩ := d i q k ne
    exact ⟨_,(e j).property,(labelAt e lastColor j).trans w,by rw [← spec,l];decide⟩
  · exact ⟨(e 6).property,(labelAt e lastColor 6).trans (by decide)⟩
  · intro i u
    obtain ⟨i,rfl⟩ := allRows e i u
    rw [labelAt]
    intro q
    rw [← spec,t i q];decide
  intro k ne
  obtain ⟨z,l,y,j⟩ := g k ne
  refine ⟨_,(e z).property,(labelAt e lastColor z).trans l,?_,?_⟩
  · intro i u
    obtain ⟨i,rfl⟩ := allRows e i u
    rw [labelAt,← spec];exact y i
  intro i u
  obtain ⟨i,rfl⟩ := allRows e i u
  rw [labelAt,← spec]
  intro q w
  obtain ⟨r,f⟩ := j i q w
  exact ⟨r,fun m => f (e.injective (Subtype.ext m))⟩

theorem finish (h : Saturated F) (r : Rank F.2 3 (fun y => y ∈ T F x))
    (l : Last F x) : (sys F h.1).Bound 4 := by
  obtain ⟨e,eq⟩ := l
  apply Three.separateTail (x := x) h
  intro W cov
  apply LastSwap.payment W h.1 (lastData h.1 e eq) r
  intro v a y b
  rcases cov v a y b with p|p|p
  · exact .inl (.inl p)
  · exact .inl (.inr p)
  exact .inr p
end
end Relative.Eight
