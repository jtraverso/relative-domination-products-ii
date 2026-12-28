import Relative.EightSound
import Relative.Inner

namespace Relative.Eight
open Finset Three ShapeTree Saturation

def weak (P : M 8) (c : Labels 8) :=
  (∃ z, ∀ y, P z y = true → c y = 0) ∧
  (∀ i, c i ≠ 0 → ∀ y, c y = c i → P i y = true) ∧
  (∀ i, c i = 0 → ∀ k, k ≠ 0 → ∃ y, c y = k ∧ P i y = false)
instance (P : M 8) (c : Labels 8) : Decidable (weak P c) := by unfold weak;infer_instance

def left (k : Fin 5) : Labels 8 :=
  match k.val with
  | 0 => v 1 1 2 0 2 0 0 0
  | 1 => v 2 2 0 1 0 1 0 0
  | 2 | 3 => v 1 1 2 0 0 0 2 0
  | _ => v 0 0 0 1 0 1 2 2
def right (k : Fin 5) : Labels 8 :=
  match k.val with
  | 0 => v 0 0 0 1 0 1 2 2
  | 1 => v 0 0 1 0 1 0 2 2
  | 2 | 3 => v 0 0 0 1 2 1 0 2
  | _ => left k

theorem five : ∀ k : Fin 5, weak (graph k.val) (left k) ∧ weak (graph k.val) (right k) ∧
    ((∀ i, left k i = 0 → right k i ≠ 0) ∨ Supply (graph k.val) (left k) 0) := by
  decide +kernel

open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem lift (hv : Valid F) (e : V ≃ T F x) (k : Fin 5) (eq : entries F e = graph k.val)
    (c : Labels 8) (s : weak (graph k.val) c) (m : Has e c F 0) :
    Inner.Data F (T F x) (label e c) ∧
      (∃ z ∈ T F x, ∀ y ∈ T F x, y ∈ F.1 z → label e c y = 0) := by
  have spec (i j) : graph k.val i j = true ↔ (e j).val ∈ F.1 (e i).val := by
    rw [← eq,entries,decide_eq_true_eq]
  have cent : ∃ z ∈ T F x, ∀ y ∈ T F x, y ∈ F.1 z → label e c y = 0 := by
    obtain ⟨z,t⟩ := s.1
    refine ⟨_,(e z).property,?_⟩
    intro y u
    obtain ⟨i,rfl⟩ := allRows e y u
    rw [labelAt,← spec];exact t i
  refine ⟨?_,cent⟩
  constructor
  · obtain ⟨a,d,t⟩ := m
    refine ⟨a,d,?_⟩
    intro y u
    obtain ⟨i,rfl⟩ := allRows e y u
    rw [labelAt];exact t i
  · obtain ⟨z,l,g⟩ := cent
    exact ⟨z,l,g _ l (hv.1 z)⟩
  · intro i m' d y u
    obtain ⟨i,rfl⟩ := allRows e i m'
    obtain ⟨j,rfl⟩ := allRows e y u
    rw [labelAt] at d
    rw [labelAt,labelAt,← spec];exact s.2.1 i d j
  intro i t
  obtain ⟨i,rfl⟩ := allRows e i t
  rw [labelAt]
  intro q l ne
  obtain ⟨j,w,a⟩ := s.2.2 i q l ne
  exact ⟨_,(e j).property,(labelAt e c j).trans w,by rw [← spec,a];decide⟩

theorem firstFive (h : Saturated F) (sp : Sparse F)
    (r : Rank F.2 3 (fun y => y ∈ T F x)) (e : V ≃ T F x)
    (k : Fin 5) (eq : entries F e = graph k.val) : (sys F h.1).Bound 4 := by
  obtain ⟨a,b,g⟩ := five k
  have alt : Has e (left k) F 0 ∨ Has e (right k) F 0 := by
    rcases g with d|d
    · exact eitherSupply h e d
    have box : Box F e (graph k.val) (graph k.val) := by
      rw [← eq]
      exact ⟨fun _ _ m => of_decide_eq_true m,fun _ _ m => decide_eq_true m⟩
    exact .inl (supply box h.1
      (fun i j => bluePairs h sp (e i).property (e j).property) d)
  apply separateTail (x := x) h
  rcases alt with m|m
  · exact Inner.applyRule h.1 (lift h.1 e k eq _ a m).1 r (lift h.1 e k eq _ a m).2
  exact Inner.applyRule h.1 (lift h.1 e k eq _ b m).1 r (lift h.1 e k eq _ b m).2

def Last (F : Frame X) (x : X) :=
  ∃ e : V ≃ T F x, entries F e = graph 5

theorem narrow (h : Saturated F) (sp : Sparse F)
    (r : Rank F.2 3 (fun y => y ∈ T F x)) (l : Listed F x)
    (n : ¬ Last F x) : (sys F h.1).Bound 4 := by
  obtain ⟨e,k,t⟩ := l
  by_cases a : k.val < 5
  · exact firstFive h sp r e ⟨k.val,a⟩ t
  have b : k.val = 5 := by omega
  rw [b] at t
  exact (n ⟨e,t⟩).elim
end
end Relative.Eight
