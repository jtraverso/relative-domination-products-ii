import Relative.DenseRows
import Relative.Multiplicity
namespace Relative.Dense
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k l : ℕ}

/-- Factor every center through n labels on just one side. -/
theorem multiLower (lt : k < n) (pos : 0 < l) {O : Type*} (D : Finset O)
    (f : O → Vertex n k)
    (cov : ∀ s, l ≤ (D.filter fun o => closed (graph n k) (f o) (row false s)).card) :
    l + k * quota l (n-k) ≤ D.card := by
  choose g hg using replace lt
  let hits (i : Fin n) (s : Mask n k) := i ∉ s.val
  have rk : ∀ T ⊆ (univ : Finset (Fin n)), (∀ s, ∃ i ∈ T, hits i s) → k+1 ≤ T.card := by
    intro T t a
    by_contra! small
    obtain ⟨B,h,_,b⟩ := exists_subsuperset_card_eq t (show T.card ≤ k by omega)
      (show k ≤ (univ : Finset (Fin n)).card by simp; omega)
    obtain ⟨i,m,u⟩ := a ⟨B,b⟩
    exact u (h m)
  have m := multicoverCost univ hits rk (by simpa using lt) pos D (fun o => g (f o))
    (fun _ _ => mem_univ _) (by
      intro s
      refine (cov s).trans (card_le_card ?_)
      intro o m
      simp only [mem_filter]
      exact ⟨(mem_filter.mp m).1,hg _ _ _ (mem_filter.mp m).2⟩)
  simpa using m

/-- Every substock of the indicated size in the q-layer array is optimal. -/
theorem multiUpper (hk : 0 < k) (lt : k < n) (pos : 0 < l) :
    ∃ D : Finset (Fin n × Fin (quota l (n-k))),
      D.card = l + k * quota l (n-k) ∧
      ∀ v : Vertex n k, l ≤ (D.filter fun o => closed (graph n k) (diag o.1) v).card := by
  let q := quota l (n-k)
  have fits : l + k*q ≤ n*q := by
    have t := Nat.add_le_add_right (quotaUpper (Nat.sub_pos_of_lt lt) pos) (k*q)
    rwa [← Nat.add_mul,Nat.sub_add_cancel lt.le] at t
  obtain ⟨D,_,e⟩ := exists_subset_card_eq
    (show l + k*q ≤ (univ : Finset (Fin n × Fin q)).card by simpa using fits)
  refine ⟨D,e,?_⟩
  intro v
  let M := miss v ×ˢ (univ : Finset (Fin q))
  have sz : M.card ≤ k*q := by
    unfold M
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right q (missBound hk v)
  have a : l ≤ (D \ M).card := by
    have ci := card_sdiff_add_card_eq_card (show D ∩ M ⊆ D from inter_subset_left)
    have cm : (D ∩ M).card ≤ M.card := card_le_card inter_subset_right
    have same : D \ (D ∩ M) = D \ M := by ext; simp
    rw [same] at ci
    omega
  apply a.trans
  apply card_le_card
  intro o m
  exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,hit _ _ (fun h =>
    (mem_sdiff.mp m).2 (mem_product.mpr ⟨h,mem_univ _⟩))⟩

theorem dual (lt : k < n) {O : Type*} (D : Finset O) (f : O → Vertex n k) (l : ℕ)
    (cov : ∀ x, l ≤ (D.filter fun o => closed (graph n k) (f o) x).card) :
    n*l ≤ D.card * (n-k) := by
  by_cases pos : 0 < l
  · have a := multiLower lt pos D f (fun s => cov (row false s))
    have b := Nat.mul_le_mul_left k (quotaUpper (Nat.sub_pos_of_lt lt) pos)
    rw [Nat.mul_comm (n-k),← Nat.mul_assoc] at b
    have c := Nat.add_le_add_left b (l*(n-k))
    rw [← Nat.add_mul,Nat.mul_comm l,← Nat.add_mul,Nat.sub_add_cancel lt.le] at c
    exact c.trans (Nat.mul_le_mul_right _ a)
  simp [show l = 0 by omega]

theorem primal (hk : 0 < k) (v : Vertex n k) :
    n-k ≤ (univ.filter fun i => closed (graph n k) (diag i) v).card := by
  have sz : n-k ≤ (univ \ miss v).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left (missBound hk v) _
  refine sz.trans (card_le_card ?_)
  intro i m
  exact mem_filter.mpr ⟨mem_univ _,hit _ _ (mem_sdiff.mp m).2⟩

end
end Relative.Dense
