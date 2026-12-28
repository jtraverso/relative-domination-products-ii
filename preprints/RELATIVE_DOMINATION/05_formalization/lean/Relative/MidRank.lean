import Relative.Leaves
namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem twoMiss (h : Saturated F) {s t : Finset X} (a : s ∈ F.2) (b : t ∈ F.2)
    (cov : T F x ⊆ s ∪ t) : 2 ≤ (K F x \ (s ∪ t)).card := by
  by_contra! small
  have r := red h (show K F x \ (s ∪ t) ⊆ K F x from sdiff_subset) (by omega)
  have cost := pairs h.1 a b _ (singleton_subset_iff.mpr r) (by
    intro y m
    refine ⟨_,mem_singleton_self _,mem_insert.mpr ?_⟩
    by_cases d : y = x
    · exact .inl d
    refine .inr (mem_sdiff.mpr ⟨?_,m⟩)
    by_contra n
    exact m (cov (mem_filter.mpr ⟨mem_univ _,d,n⟩)))
  rw [card_singleton] at cost
  contradiction

/-- An unavailable trace off the isolate can be completed on T by one trace. -/
theorem fillTail (h : Saturated F) {s : Finset X} (d : x ∉ s) (n : s ∉ F.2) :
    ∃ t ∈ F.2, T F x ⊆ s ∪ t := by
  obtain ⟨A,l,size,g⟩ := missing h s n
  obtain ⟨a,b,c⟩ := g x d
  have e := avoids h (l b) c
  let B := A.erase a
  have u : B.card ≤ 1 := by
    unfold B
    rw [card_erase_of_mem b];omega
  have z : ∃ t ∈ F.2, ∀ v ∈ B, v = t := by
    by_cases m : B.Nonempty
    · obtain ⟨w,f⟩ := m
      exact ⟨w,l (mem_erase.mp f).2,fun v j => card_le_one.mp u v j w f⟩
    exact ⟨_,singles h x,fun v j => (m ⟨v,j⟩).elim⟩
  obtain ⟨t,k,f⟩ := z
  refine ⟨t,k,?_⟩
  intro y r
  by_cases w : y ∈ s
  · exact mem_union_left _ w
  obtain ⟨v,p,q⟩ := g _ w
  have ne : v ≠ a := fun eq => disjoint_left.mp e (eq ▸ q) r
  exact mem_union_right _ (f v (mem_erase.mpr ⟨ne,p⟩) ▸ q)

/-- Full extension across K is dual to failure of a single supplier on the
remaining part of T. This uses saturation, with no order or tail-rank bound. -/
theorem coreDual (h : Saturated F) {s : Finset X} (d : x ∉ s) :
    s ∪ K F x ∈ F.2 ↔ T F x \ s ∉ F.2 := by
  constructor
  · intro a b
    have l := twoMiss h a b (x := x) (by
      intro y m
      by_cases w : y ∈ s
      · exact mem_union_left _ (mem_union_left _ w)
      exact mem_union_right _ (mem_sdiff.mpr ⟨m,w⟩))
    rw [sdiff_eq_empty_iff_subset.mpr
      (show K F x ⊆ s ∪ K F x ∪ (T F x \ s) from
        subset_union_right.trans subset_union_left),card_empty] at l
    contradiction
  intro b
  by_contra n
  obtain ⟨t,a,f⟩ := fillTail h (x := x) (by simp [K,d]) n
  apply b (down h a ?_)
  intro y m
  obtain ⟨v,w⟩ := mem_sdiff.mp m
  exact (mem_union.mp (f v)).resolve_left
    (fun u => (mem_union.mp u).elim w (mem_filter.mp v).2.2)

theorem coreOnly (h : Saturated F) (x : X) : K F x ∈ F.2 ↔ T F x ∉ F.2 := by
  simpa using coreDual h (x:=x) (s:=∅) (by simp)

theorem coreSupplier (h : Saturated F) (r : Rank F.2 2 (fun z => z ∈ T F x)) :
    K F x ∈ F.2 := by
  apply (coreOnly h x).mpr
  intro a
  have b := r _ (singleton_subset_iff.mpr a) (fun _ m => ⟨_,mem_singleton_self _,m⟩)
  rw [card_singleton] at b
  contradiction

theorem redExtension (h : Saturated F) {s u : Finset X} (a : s ∈ F.2) (d : x ∉ s)
    (b : u ∈ F.2) (e : x ∈ u) (l : K F x ⊆ s ∪ u) : s ∪ K F x ∈ F.2 := by
  apply (coreDual h d).mpr
  intro c
  have f := pairs h.1 a b _ (singleton_subset_iff.mpr c) (by
    intro y m
    have ne : y ≠ x := by rintro rfl;exact m (mem_union_right _ e)
    have t : y ∈ T F x := mem_filter.mpr ⟨mem_univ y,ne,fun g => m (l g)⟩
    exact ⟨_,mem_singleton_self _,mem_sdiff.mpr ⟨t,fun g => m (mem_union_left _ g)⟩⟩)
  rw [card_singleton] at f
  contradiction

theorem fillCritical (h : Saturated F) {s : Finset X} (a : s ∈ F.2) (d : x ∉ s)
    (l : (K F x \ s).card ≤ 1) : s ∪ K F x ∈ F.2 := by
  apply redExtension h a d (red h sdiff_subset l) (mem_insert_self ..)
  intro y m
  by_cases u : y ∈ s
  · exact mem_union_left _ u
  exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨m,u⟩))

theorem coreEdge (h : Saturated F) (a : F.1 x = {x}) {i j}
    (l : (K F x \ F.1 i).card ≤ 1) (r : (K F x \ F.1 j).card ≤ 1)
    (u : i ∈ K F x) (v : j ∈ K F x) : j ∈ F.1 i := by
  have away (y) (m : y ∈ K F x) : x ∉ F.1 y := by
    intro e
    have z := h.1.2.1 _ _ e
    rw [a,mem_singleton] at z
    exact (mem_filter.mp m).2.1 z
  exact edge h i j
    (down h (fillCritical h (h.1.2.2.1 _) (away i u) l)
      (insert_subset (mem_union_right _ v) subset_union_left))
    (down h (fillCritical h (h.1.2.2.1 _) (away j v) r)
      (insert_subset (mem_union_right _ u) subset_union_left))

end
end Relative.Saturation
