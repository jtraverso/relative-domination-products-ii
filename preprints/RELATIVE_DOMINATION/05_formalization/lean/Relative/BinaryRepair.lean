import Relative.Basic
namespace Relative.Binary
open Finset
open scoped Classical
noncomputable section
variable {H C : Type} [Fintype H] [Fintype C] [DecidableEq C]

/-- A column still needs b if no affordable original palette supplies it. -/
def need (J : SimpleGraph H) (R : Finset H) (P : H → Finset C) (w : H → ℕ) (b : C) :=
  R.filter fun z => ¬ ∃ u, closed J u z ∧ b ∈ P u ∧ (P u).card ≤ w u

theorem independent (J : SimpleGraph H) (S : Finset H) :
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) ∧ Dominates (closed J) I S := by
  let good := fun I : Finset H => ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v
  obtain ⟨I,m,best⟩ := exists_maximal
    (show (S.powerset.filter good).Nonempty from ⟨∅,by simp [good]⟩)
  obtain ⟨t,f⟩ := mem_filter.mp m
  have inc := mem_powerset.mp t
  refine ⟨I,inc,f,?_⟩
  intro v a
  by_contra no
  have n : ∀ u ∈ I, ¬ closed J u v := fun u p e => no ⟨u,p,e⟩
  have q : good (insert v I) := by
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|x <;> rcases mem_insert.mp hj with rfl|y
    · exact J.loopless _ e
    · exact n _ y (.inr (J.symm e))
    · exact n _ x (.inr e)
    · exact f _ x _ y e
  exact n v ((best (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset a inc),q⟩)
    (subset_insert ..)) (mem_insert_self ..)) (self _ _)

theorem repair (J : SimpleGraph H) (R : Finset H) (P : H → Finset C) (w : H → ℕ)
    (b j : C) (ne : b ≠ j)
    (excess : ∀ u, w u < (P u).card → j ∈ P u ∧ ((P u).erase b).card ≤ w u)
    (fit : ∀ u ∈ need J R P w b, (insert b ((P u).erase j)).card ≤ w u)
    (support : ∀ u ∈ need J R P w b, ∃ v, J.Adj v u ∧ w v < (P v).card)
    (ordinary : ∀ u ∈ R, ∀ c, c ≠ b → ∃ v, closed J v u ∧ c ∈ P v ∧
      (v = u ∨ c ≠ j ∨ v ∉ need J R P w b)) :
    Fintype.card C * gamma (closed J) R ≤ ∑ v, w v := by
  obtain ⟨I,sub,ind,dom⟩ := independent J (need J R P w b)
  let Q (v) := if v ∈ I then insert b ((P v).erase j)
    else if w v < (P v).card then (P v).erase b else P v
  have paid (v) : (Q v).card ≤ w v := by
    unfold Q
    split
    next h => exact fit _ (sub h)
    split
    next h => exact (excess v h).2
    next h => exact Nat.le_of_not_lt h
  have keep (v) (c) (m : c ∈ P v) (d : c ≠ b) (s : c ≠ j ∨ v ∉ I) : c ∈ Q v := by
    unfold Q
    split
    next h => exact mem_insert_of_mem (mem_erase.mpr ⟨s.resolve_right (not_not.mpr h),m⟩)
    split
    · exact mem_erase.mpr ⟨d,m⟩
    · exact m
  refine (countPalettes R Q ?_).trans (monoSum fun v _ => paid v)
  intro c u hu
  by_cases p : c = b
  · subst c
    by_cases a : u ∈ need J R P w b
    · obtain ⟨v,x,e⟩ := dom u a
      exact ⟨v,by simp [Q,x],e⟩
    have ok : ∃ v, closed J v u ∧ b ∈ P v ∧ (P v).card ≤ w v := by
      by_contra f; exact a (mem_filter.mpr ⟨hu,f⟩)
    obtain ⟨v,e,m,l⟩ := ok
    exact ⟨v,by by_cases i : v ∈ I <;> simp [Q,Nat.not_lt.mpr l,i,m],e⟩
  by_cases t : c = j ∧ u ∈ I
  · obtain ⟨rfl,x⟩ := t
    obtain ⟨v,e,k⟩ := support _ (sub x)
    exact ⟨v,keep v _ (excess v k).1 ne.symm (.inr (fun y => ind _ y _ x e)),.inr e⟩
  obtain ⟨v,e,m,o⟩ := ordinary u hu c p
  refine ⟨v,keep _ _ m p ?_,e⟩
  rcases o with rfl|d|n
  · exact or_iff_not_imp_left.mpr fun h x => t ⟨not_not.mp h,x⟩
  · exact .inl d
  · exact .inr (fun x => n (sub x))
end
end Relative.Binary
