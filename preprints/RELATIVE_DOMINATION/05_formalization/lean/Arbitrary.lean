import Relative.ReceptionGap
import Relative.FreePass
import Amplification
namespace Relative.FreeFive
open Finset SimpleGraph Input Chip
open scoped Classical
noncomputable section
variable {Y V H : Type}

/-- No assumption on the length, redundancy, or alphabet of the added masks. -/
theorem unrestricted (ys : List ℕ) : (system ys).Bound 5 ↔ RankFive ys := by
  refine ⟨rankOfBound ys,?_⟩
  intro rk
  apply bound (g := (system ys).g)
  intro E l sub shortfall
  by_contra! bad
  let A := E.filter (fun j => j ∈ baseList ++ ys)
  have cov : Covers ys (A ∪ l.toFinset) := by
    constructor
    · intro j m
      rcases mem_union.mp m with h|h
      · exact (mem_filter.mp h).2
      exact List.mem_append_left _ (sub _ (List.mem_toFinset.mp h))
    intro x
    by_cases b : ∃ j ∈ E, (system ys).g j x
    · obtain ⟨j,m,p,q⟩ := b
      exact ⟨j,mem_union_left _ (mem_filter.mpr ⟨m,p⟩),q⟩
    obtain ⟨j,m,t⟩ := bad x (by simpa using b)
    exact ⟨j,mem_union_right _ (List.mem_toFinset.mpr m),t⟩
  have card := (rk _ cov).trans ((card_union_le ..).trans
    (Nat.add_le_add (show A.card ≤ E.card from card_filter_le ..) (List.toFinset_card_le (l := l))))
  omega

/-- Each fixed mask may be supplied by any exterior label containing it.
There may be infinitely many exterior labels. -/
def IncludesBase (g : Y → X → Prop) :=
  ∀ j ∈ baseList, ∃ y, ∀ x : X, j.testBit x.val = true → g y x

theorem indexed (g : Y → X → Prop) (inc : IncludesBase g) :
    (sys g).Bound 5 ↔ Safe g := by
  refine ⟨?_,bound⟩
  intro ok E l sub lt
  by_contra! bad
  have hv : ∀ j : ℕ, ∃ y, j ∈ l → ∀ x : X, j.testBit x.val = true → g y x := by
    intro j
    by_cases m : j ∈ l
    · obtain ⟨y,t⟩ := inc j (sub j m)
      exact ⟨y,fun _ => t⟩
    obtain ⟨y,_⟩ := inc 15 (by decide)
    exact ⟨y,fun t => (m t).elim⟩
  choose f h using hv
  have low := (sys g).necessary 5 ok ∅ (E ∪ l.toFinset.image f) (by
    intro x
    right
    by_cases t : ∃ j ∈ E, g j x
    · obtain ⟨j,m,u⟩ := t
      exact ⟨j,mem_union_left _ m,u⟩
    obtain ⟨j,m,u⟩ := bad x (by simpa using t)
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr m)),h j m x u⟩)
  rw [card_empty,zero_add] at low
  have small := low.trans ((card_union_le ..).trans
    (Nat.add_le_add (Nat.le_refl _) (card_image_le.trans (List.toFinset_card_le (l := l)))))
  omega

theorem arbitraryProduct (ys : List ℕ) (r : RankFive ys)
    (G : SimpleGraph V) (J : SimpleGraph H) (U : Finset V) (R : Finset H)
    (label : V → X ⊕ ℕ)
    (rows : ∀ x, ∃ u ∈ U, label u = .inl x ∧
      ∀ v, closed G v u → Sum.elim (system ys).f (system ys).g (label v) x) :
    5 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.representatives ((unrestricted ys).mpr r) G J U R label rows

theorem arbitraryRepair (ys : List ℕ) (r : RankFive ys)
    (J : SimpleGraph H) (R : Finset H) (Q : Finset ((X ⊕ ℕ) × H)) :
    5 * gamma (closed J) R ≤ Q.card + (system ys).repairCost J R Q :=
  System.repaired ((unrestricted ys).mpr r) J R Q
end
end Relative.FreeFive
