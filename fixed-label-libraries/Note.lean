import Optimized
import Arbitrary

/- Standalone client of the released Paper II project. -/
namespace Relative.LibraryNote
open Input Chip Finset
open scoped Classical

/-- The same counting argument works for any separated subfamily. -/
theorem packing {n : ℕ} {E : List (List ℕ)} (A : Fin n → List ℕ)
    (listed : ∀ i, A i ∈ E)
    (apart : ∀ i j, i ≠ j → ∀ L, RankFive L → Down L (A i) → Down L (A j) → False)
    {Z : Type} [Fintype Z] (L : Z → List ℕ) (rank : ∀ z, RankFive (L z))
    (w : Z → ℕ) (d : ℕ)
    (dom : ∀ ys ∈ E, d ≤ ∑ z, if Down (L z) ys then w z else 0) :
    n * d ≤ ∑ z, w z := by
  let f (i : Fin n) (z : Z) := if Down (L z) (A i) then w z else 0
  have cap (z : Z) : (∑ i, f i z) ≤ w z := by
    by_cases t : ∃ i, Down (L z) (A i)
    · obtain ⟨i,h⟩ := t
      have other (j : Fin n) (_ : j ∈ univ) (ne : j ≠ i) : f j z = 0 :=
        if_neg (fun b => apart j i ne _ (rank z) b h)
      rw [sum_eq_single_of_mem i (mem_univ _) other]
      exact (if_pos h).le
    push Not at t
    simp [f,t]
  calc
    _ = ∑ _i : Fin n, d := by simp
    _ ≤ ∑ i, ∑ z, f i z := monoSum (fun i _ => dom _ (listed i))
    _ = ∑ z, ∑ i, f i z := swapSum f
    _ ≤ _ := monoSum (fun z _ => cap z)

theorem fractionalSix {Z : Type} [Fintype Z] (L : Z → List ℕ)
    (rank : ∀ z, RankFive (L z)) (w : Z → ℕ) (d : ℕ)
    (dom : ∀ ys ∈ original, d ≤ ∑ z, if Down (L z) ys then w z else 0) :
    6 * d ≤ ∑ z, w z := by
  apply packing Input.anchor anchorMem _ L rank w d dom
  intro i j ne xs r a b
  have both : Down xs (Input.anchor i ++ Input.anchor j) := by
    intro y h
    exact (List.mem_append.mp h).elim (a y) (b y)
  obtain ⟨s,c,k⟩ := clash i j ne
  exact (by decide : ¬ 5 ≤ 4) ((Compact.rankMono both r s c).trans k)

theorem fractionalThirtySix {Z : Type} [Fintype Z] (L : Z → List ℕ)
    (rank : ∀ z, RankFive (L z)) (w : Z → ℕ) (d : ℕ)
    (dom : ∀ ys ∈ entries, d ≤ ∑ z, if Down (L z) ys then w z else 0) :
    36 * d ≤ ∑ z, w z := by
  apply packing Compact.anchor Compact.listed _ L rank w d dom
  intro i j ne xs r a b
  rcases lt_or_gt_of_ne ne with h|h
  · exact Compact.separate h xs r a b
  exact Compact.separate h xs r b a

set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

theorem inventory : original.length = 13 ∧ original.Nodup ∧
    original.flatten.toFinset = alphabet.toFinset ∧ alphabet.length = 17 ∧
    entries.Nodup ∧ (entries.drop 17).length = 227 ∧
    ((entries.drop 17).filter (fun l => l.length == 1)).length = 17 ∧
    ((entries.drop 17).filter (fun l => l.length == 2)).length = 210 := by
  decide +kernel

/-- Convert the published branching test to the rank predicate. -/
theorem ofValid (xs : List ℕ) (h : valid xs = true) : RankFive xs := by
  intro s hs
  refine Input.sound _ _ _ _ h hs.1 ?_
  intro i hi
  have n : i < 11 := by simp [order] at hi; omega
  exact Or.inr (hs.2 ⟨i,n⟩)

/-- A rank-five triple missed by every member of this particular optimal family. -/
theorem missed : RankFive [18,69,552] ∧ (system [18,69,552]).Bound 5 ∧
    ¬ Compact.Covered [18,69,552] := by
  have rk := ofValid [18,69,552] (by decide +kernel)
  refine ⟨rk,(FreeFive.unrestricted _).mpr rk,?_⟩
  unfold Compact.Covered Down
  decide +kernel

/-- Adding row 7 to the last mask breaks rank five but passes every pair test. -/
theorem failedPairTest :
    (∀ x ∈ [18,69,680], ∀ y ∈ [18,69,680], RankFive [x,y]) ∧
    Covers [18,69,680] {18,69,680,1280} ∧ ¬ (system [18,69,680]).Bound 5 := by
  have pairs : ∀ x ∈ [18,69,680], ∀ y ∈ [18,69,680], valid [x,y] = true := by
    decide +kernel
  have cov : Covers [18,69,680] {18,69,680,1280} := by
    unfold Covers
    decide +kernel
  refine ⟨fun x hx y hy => ofValid _ (pairs x hx y hy), cov, fun h => ?_⟩
  have bad := rankOfBound _ h _ cov
  exact (by decide : ¬ 5 ≤ ({18,69,680,1280} : Finset ℕ).card) bad

/-- The displayed grouping, with zero-based indices from the frozen data. -/
theorem grouping : original.length = indices.length ∧
    indices.toFinset = {1,3,6,8,12,15} ∧
    ∀ i : Fin 13, Down (entries[indices[i.val]!]!) (original[i.val]!) := by
  unfold Down
  decide +kernel

theorem entryScope : ∀ ys ∈ entries, Compact.ReducedScope ys ∧ RankFive ys := by
  have finiteTest : ∀ ys ∈ entries, Bags.Scope ys := by
    unfold Bags.Scope
    decide +kernel
  intro ys hy
  have refl : Down ys ys := fun m hm => ⟨m,List.mem_append_right _ hm,fun _ h => h⟩
  exact ⟨⟨ys,finiteTest ys hy,refl,refl⟩,(Input.five ys hy).2⟩

/-- The same 36 indexed libraries work throughout the reduced domain. -/
theorem domainUpper : (∀ i, RankFive (Compact.lib i)) ∧
    ∀ ys, Compact.ReducedScope ys → RankFive ys →
      ∃ i : Fin 36, Down (Compact.lib i) ys := by
  refine ⟨fun i => rankOfBound _ (Compact.pay i), ?_⟩
  intro ys sc rk
  obtain ⟨xs,hx,h⟩ := (Compact.criterion ys sc).2.mp rk
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hx
  have len : Compact.family.length = 36 := by rfl
  refine ⟨⟨j,by omega⟩,?_⟩
  unfold Compact.lib
  change Down Compact.family[j]! ys
  rw [getElem!_pos Compact.family j hj,eq]
  exact h

theorem domainLower {Z : Type} [Fintype Z] (L : Z → List ℕ)
    (rank : ∀ z, RankFive (L z)) (w : Z → ℕ) (d : ℕ)
    (dom : ∀ ys, Compact.ReducedScope ys → RankFive ys →
      d ≤ ∑ z, if Down (L z) ys then w z else 0) :
    36 * d ≤ ∑ z, w z := by
  apply fractionalThirtySix L rank w d
  intro ys h
  exact dom ys (entryScope ys h).1 (entryScope ys h).2

/-- The upper certificate is feasible at every positive common denominator. -/
theorem unitWeights {n : ℕ} (L : Fin n → List ℕ) (d : ℕ) :
    (∑ _i : Fin n, d) = n * d ∧
    ∀ ys, (∃ i, Down (L i) ys) →
      d ≤ ∑ i, if Down (L i) ys then d else 0 := by
  refine ⟨by simp, ?_⟩
  rintro ys ⟨j,hj⟩
  let f (i : Fin n) := if Down (L i) ys then d else 0
  calc
    d = f j := (if_pos hj).symm
    _ ≤ f j + ∑ i ∈ univ.erase j, f i := Nat.le_add_right _ _
    _ = ∑ i, f i := add_sum_erase _ f (mem_univ j)

theorem sixUpper : (∀ i, RankFive (chosen i)) ∧
    ∀ ys ∈ original, ∃ i, Down (chosen i) ys :=
  ⟨fun i => rankOfBound _ (chosenBounds i), sixMaps⟩

theorem concreteClashes :
    Covers [109,295] {640,1040,109,295} ∧
    Covers ([109,853] ++ [234,470]) {15,1024,853,234} ∧
    Covers (Compact.anchor 0 ++ Compact.anchor 1) {234,453,512,1040} := by
  unfold Covers
  decide +kernel

theorem boundary :
    (∀ x ∈ [18,69,552], ∀ y ∈ [18,69,552], RankFive [x,y]) ∧
    ¬ RankFive [18,69,680] ∧ ¬ Compact.Covered [18,69,680] ∧
    (∀ x : Fin 11, (680 : ℕ).testBit x.val = true ↔
      (552 : ℕ).testBit x.val = true ∨ x.val = 7) ∧
    (∀ x : Fin 11, (∀ m ∈ [18,69,680], (m : ℕ).testBit x.val = false) ↔
      x.val = 8 ∨ x.val = 10) := by
  refine ⟨?_, fun r => failedPairTest.2.2 ((FreeFive.unrestricted _).mpr r),
    fun c => failedPairTest.2.2 (Compact.ofCovered c), ?_, ?_⟩
  · intro x hx y hy
    apply Compact.rankMono (ys := [18,69,552]) _ missed.1
    intro m hm
    have t : m ∈ [18,69,552] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl
      · exact hx
      · exact hy
    exact ⟨m,List.mem_append_right _ t,fun _ h => h⟩
  · decide +kernel
  · decide +kernel

#print axioms boundary
#print axioms unitWeights
#print axioms sixUpper
#print axioms concreteClashes
#print axioms grouping
#print axioms entryScope
#print axioms domainUpper
#print axioms domainLower
#print axioms packing
#print axioms fractionalSix
#print axioms fractionalThirtySix
#print axioms inventory
#print axioms ofValid
#print axioms missed
#print axioms failedPairTest
end Relative.LibraryNote
