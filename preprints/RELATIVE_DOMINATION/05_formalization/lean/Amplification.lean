import Optimized
import Relative.ProjectedCost
import Relative.DenseFraction
namespace Relative
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {H Y : Type}
open Input Chip Saturation
/-- A single omitted row incurs the full rowwise repair cost on every
edgeless right graph. -/
theorem sharpRepair {X : Type} [Fintype X] (F : System X Y)
    (B : Finset (X ⊕ Y)) (x : X)
    (hit : ∀ y, (∃ i ∈ B, Sum.elim F.f F.g i y) ↔ y ≠ x) (R : Finset H) :
    gamma (closed (⊥ : SimpleGraph H)) R = R.card ∧
    F.repairCost (⊥ : SimpleGraph H) R (B ×ˢ R) = R.card := by
  have eg (A : Finset H) : gamma (closed (⊥ : SimpleGraph H)) A = A.card := by
    obtain ⟨D,e,d⟩ := gamma_realized (self (⊥ : SimpleGraph H)) A
    apply Nat.le_antisymm (gamma_le (fun a m => ⟨a,m,self _ _⟩))
    rw [← e]
    apply card_le_card
    intro a m
    obtain ⟨z,t,h⟩ := d a m
    rcases h with rfl|h
    · exact t
    exact False.elim h
  have holes (y : X) : F.holes (⊥ : SimpleGraph H) R (B ×ˢ R) y =
      if y = x then R else ∅ := by
    ext h
    have test (m : h ∈ R) : F.supplied (⊥ : SimpleGraph H) (B ×ˢ R) y h ↔ y ≠ x := by
      rw [← hit]
      simp [System.supplied,m]
    simp only [System.holes,mem_filter]
    by_cases m : h ∈ R
    · rw [test m]
      by_cases e : y = x <;> simp [m,e]
    split <;> simp [m]
  refine ⟨eg R,?_⟩
  unfold System.repairCost
  simp only [eg,holes]
  rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ h => by simp [h])]
  simp

theorem sharpFive (ys : List ℕ) (R : Finset H) :
    ∃ Q : Finset ((Fin 11 ⊕ ℕ) × H), Q.card = 4*R.card ∧
    (system ys).repairCost (⊥ : SimpleGraph H) R Q = R.card := by
  let B : Finset ℕ := {39,384,1040,576}
  have t : ∀ y : Fin 11, (∃ i ∈ B, i.testBit y.val = true) ↔ y ≠ 3 := by
    unfold B; decide +kernel
  let C := B.image (@Sum.inr (Fin 11) ℕ)
  have f (y) : (∃ i ∈ C, Sum.elim (system ys).f (system ys).g i y) ↔ y ≠ 3 := by
    rw [← t]
    constructor
    · rintro ⟨i,m,e⟩
      obtain ⟨j,u,rfl⟩ := mem_image.mp m
      exact ⟨j,u,e.2⟩
    rintro ⟨j,m,e⟩
    have sub : B ⊆ baseList.toFinset := by unfold B; decide +kernel
    exact ⟨_,mem_image_of_mem _ m,List.mem_append_left _ (List.mem_toFinset.mp (sub m)),e⟩
  refine ⟨C ×ˢ R,?_,(sharpRepair _ C _ f R).2⟩
  rw [card_product,show C.card = 4 by unfold C B; decide +kernel]

theorem sharpFour (g : Y → Four.X → Prop) (R : Finset H) :
    ∃ Q : Finset ((Four.X ⊕ Y) × H), Q.card = 3*R.card ∧
    (Four.sys g).repairCost (⊥ : SimpleGraph H) R Q = R.card := by
  let B : Finset Four.X := {2,3,5}
  let C := B.image (@Sum.inl Four.X Y)
  have t : ∀ y : Four.X, (∃ i ∈ B, (Four.base i).testBit y.val = true) ↔ y ≠ 8 := by
    unfold B; decide +kernel
  have f (y) : (∃ i ∈ C, Sum.elim (Four.sys g).f (Four.sys g).g i y) ↔ y ≠ 8 := by
    rw [← t]
    constructor
    · rintro ⟨i,m,e⟩
      obtain ⟨j,u,rfl⟩ := mem_image.mp m
      exact ⟨j,u,e⟩
    rintro ⟨j,m,e⟩
    exact ⟨_,mem_image_of_mem _ m,e⟩
  refine ⟨C ×ˢ R,?_,(sharpRepair _ C _ f R).2⟩
  unfold C
  rw [card_product,card_image_of_injective _ Sum.inl_injective,show B.card = 3 by unfold B; decide]

theorem repairFive (ys : List ℕ) (scope : Compact.ReducedScope ys) (r : RankFive ys)
    (J : SimpleGraph H) (R : Finset H) (Q : Finset ((Fin 11 ⊕ ℕ) × H)) :
    5 * gamma (closed J) R ≤ Q.card + (system ys).repairCost J R Q :=
  System.repaired ((Compact.criterion ys scope).1.mpr r) _ _ _

theorem repairFour (F : System X9 Y) (symm : ∀ i j, F.f i j → F.f j i)
    (rank : F.SingleColumn) (J : SimpleGraph H) (R : Finset H)
    (Q : Finset ((X9 ⊕ Y) × H)) :
    4 * gamma (closed J) R ≤ Q.card + F.repairCost J R Q :=
  System.repaired ((F.nineCriterion symm).mpr rank) _ _ _

namespace Dense
/-- The integral rank and the fractional excess over one are independently
prescribed. The fractional statement uses integer multiplicities. -/
theorem amplification {k m : ℕ} (pos : 0 < k) (big : 2 ≤ m)
    (J : SimpleGraph H) (R : Finset H) :
    let n := (m+1)*k
    let G := graph n k
    G.Connected ∧
    ((∀ S, Packing G S → S.card ≤ 1) ∧ ∃ S, Packing G S ∧ S.card = 1) ∧
    gamma (closed G) univ = k+1 ∧
    (k+1) * gamma (closed J) R ≤ gamma (closed (G □ J)) (univ ×ˢ R) ∧
    (∀ v, m*k ≤ (univ.filter fun i => closed G (diag i) v).card) ∧
    (∀ (O : Type) (D : Finset O) (f : O → Vertex n k) (l : ℕ),
      (∀ x, l ≤ (D.filter fun o => closed G (f o) x).card) → (m+1)*l ≤ D.card*m) := by
  have large : 2*k < (m+1)*k := Nat.mul_lt_mul_of_pos_right (by omega) pos
  have lt : k < (m+1)*k := by omega
  have eq : (m+1)*k-k = m*k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  refine ⟨connected pos large,packingOne pos large,rank pos lt,product lt J R,?_,?_⟩
  · intro v
    exact eq.ge.trans (primal pos v)
  intro O D f l cov
  have h := dual lt D f l cov
  rw [eq,Nat.mul_right_comm,← Nat.mul_assoc D.card] at h
  exact Nat.le_of_mul_le_mul_right h pos
end Dense
end
end Relative
