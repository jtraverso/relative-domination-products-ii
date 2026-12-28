import Relative.Basic
namespace Relative
open Finset
open scoped Classical
noncomputable section
variable {P X O : Type*} {k l : ℕ}

/-- For positive demand, this is the ceiling of l / d. -/
def quota (l d : ℕ) := (l-1)/d + 1

theorem quotaUpper (hd : 0 < k) (hl : 0 < l) : l ≤ k * quota l k := by
  have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((l-1)/k)) hd
  rw [Nat.mul_comm] at h
  change l-1 < k * quota l k at h
  omega

/-- Deleting any k labels leaves at least l occurrences. -/
theorem deletionCost (S : Finset P) (w : P → ℕ) (size : k < S.card) (pos : 0 < l)
    (remains : ∀ T ⊆ S, T.card = k → l ≤ ∑ i ∈ S \ T, w i) :
    l + k * quota l (S.card-k) ≤ ∑ i ∈ S, w i := by
  let q := quota l (S.card-k)
  let B := S.filter fun i => q ≤ w i
  have many : k ≤ B.card := by
    by_contra! few
    obtain ⟨T,a,b,c⟩ := exists_subsuperset_card_eq (show B ⊆ S from filter_subset _ _)
      few.le size.le
    have small (i) (m : i ∈ S \ T) : w i ≤ (l-1)/(S.card-k) := by
      have h : ¬ q ≤ w i := fun h => (mem_sdiff.mp m).2 (a (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩))
      unfold q quota at h
      omega
    have u := (remains T b c).trans (monoSum small)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset b,c,Nat.mul_comm] at u
    have v := u.trans (Nat.div_mul_le_self _ _)
    omega
  obtain ⟨T,a,c⟩ := exists_subset_card_eq many
  have b : T ⊆ S := fun _ m => (mem_filter.mp (a m)).1
  have big : k * q ≤ ∑ i ∈ T, w i := by
    rw [← c,← smul_eq_mul,← sum_const]
    exact monoSum fun _ m => (mem_filter.mp (a m)).2
  rw [← sum_sdiff b]
  exact Nat.add_le_add (remains T b c) big

/-- A support-sensitive multiplicity bound for every set system. -/
theorem multicoverCost (S : Finset P) (hit : P → X → Prop)
    (rk : ∀ T ⊆ S, (∀ x, ∃ i ∈ T, hit i x) → k+1 ≤ T.card)
    (size : k < S.card) (pos : 0 < l)
    (D : Finset O) (f : O → P) (maps : ∀ o ∈ D, f o ∈ S)
    (need : ∀ x, l ≤ (D.filter fun o => hit (f o) x).card) :
    l + k * quota l (S.card-k) ≤ D.card := by
  let w (i : P) := (D.filter fun o => f o = i).card
  have eq : D.card = ∑ i ∈ S, w i := card_eq_sum_card_fiberwise (f := f) maps
  rw [eq]
  apply deletionCost S w size pos
  intro T a t
  have gap : ∃ x, ∀ i ∈ T, ¬hit i x := by
    by_contra! all
    have := rk T a all
    omega
  obtain ⟨x,h⟩ := gap
  let A := D.filter fun o => hit (f o) x
  have sub (o) (m : o ∈ A) : f o ∈ S \ T := by
    obtain ⟨d,c⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨maps o d,fun v => h _ v c⟩
  have count : A.card = ∑ i ∈ S \ T, (A.filter fun o => f o = i).card :=
    card_eq_sum_card_fiberwise (f := f) sub
  refine (need x).trans (count.trans_le (monoSum ?_))
  intro i _
  apply card_le_card
  intro o m
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
end
end Relative
