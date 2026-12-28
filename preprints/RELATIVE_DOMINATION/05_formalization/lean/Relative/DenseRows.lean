import Relative.BlocksLift
import Relative.Geometry
namespace Relative.Dense
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n k : ℕ}

abbrev Mask (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
abbrev Vertex (n k : ℕ) := (Bool × Mask n k) ⊕ (Fin n × Bool)
def row (b : Bool) (s : Mask n k) : Vertex n k := .inl (b,s)
def diag (i : Fin n) : Vertex n k := .inr (i,false)
def side (n k : ℕ) (b : Bool) : Finset (Vertex n k) := univ.image (row b)

def sees : Vertex n k → Vertex n k → Prop
  | .inl x, .inl y => x = y
  | .inr p, .inl x => p.1 ∉ x.2.val
  | .inl x, .inr p => p.1 ∉ x.2.val
  | .inr p, .inr q => p = q ∨ p.1 ≠ q.1

theorem reverse (x y : Vertex n k) : sees x y → sees y x := by
  cases x <;> cases y <;> simp [sees,eq_comm]

def graph (n k : ℕ) := graphOf (@sees n k) reverse

theorem eqSees : closed (graph n k) = sees :=
  restore (by intro x; cases x <;> simp [sees]) reverse

def miss : Vertex n k → Finset (Fin n)
  | .inl x => x.2.val
  | .inr p => {p.1}

theorem missBound (pos : 0 < k) (v : Vertex n k) : (miss v).card ≤ k := by
  cases v with
  | inl x => exact x.2.property.le
  | inr p => simpa [miss] using pos

theorem hit (v : Vertex n k) (i : Fin n) (h : i ∉ miss v) :
    closed (graph n k) (diag i) v := by
  rw [eqSees]
  cases v with
  | inl x => exact h
  | inr p => exact Or.inr (by simpa [miss] using h)

theorem common (pos : 0 < k) (large : 2*k < n) (x y : Vertex n k) :
    ∃ v, closed (graph n k) v x ∧ closed (graph n k) v y := by
  have small := (card_union_le (miss x) (miss y)).trans
    (Nat.add_le_add (missBound pos x) (missBound pos y))
  obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (miss x ∪ miss y).card < (univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨_,hit x i (fun m => h (mem_union_left _ m)),hit y i (fun m => h (mem_union_right _ m))⟩

theorem connected (pos : 0 < k) (large : 2*k < n) : (graph n k).Connected := by
  have go (x y) (h : closed (graph n k) x y) : (graph n k).Reachable x y := by
    rcases h with rfl|e
    · exact .refl _
    exact e.reachable
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨diag ⟨0,by omega⟩⟩
  intro x y
  obtain ⟨v,h,g⟩ := common pos large x y
  exact (go _ _ (sym _ _ _ h)).trans (go _ _ g)

theorem packingOne (pos : 0 < k) (large : 2*k < n) :
    (∀ S, Packing (graph n k) S → S.card ≤ 1) ∧
    ∃ S, Packing (graph n k) S ∧ S.card = 1 := by
  constructor
  · intro S p
    refine card_le_one.mpr ?_
    intro x m y t
    obtain ⟨v,h,g⟩ := common pos large x y
    exact p x m y t v h g
  · refine ⟨{diag ⟨0,by omega⟩},?_,card_singleton _⟩
    intro x m y t _ _ _
    exact (mem_singleton.mp m).trans (mem_singleton.mp t).symm

theorem upper (pos : 0 < k) (lt : k < n) :
    gamma (closed (graph n k)) univ ≤ k+1 := by
  obtain ⟨T,_,sz⟩ := exists_subset_card_eq
    (show k+1 ≤ (univ : Finset (Fin n)).card by simpa using lt)
  refine le_trans ?_ (show (T.image (@diag n k)).card ≤ k+1 from card_image_le.trans_eq sz)
  apply gamma_le
  intro x _
  obtain ⟨i,m,t⟩ := exists_mem_notMem_of_card_lt_card
    ((missBound pos x).trans_lt (show k < T.card by omega))
  exact ⟨_,mem_image_of_mem _ m,hit x i t⟩

/-- On the real rows, one ordinary label supplies the trace of any center. -/
theorem replace (lt : k < n) (v : Vertex n k) :
    ∃ i : Fin n, ∀ b s, closed (graph n k) v (row b s) → i ∉ s.val := by
  rw [eqSees]
  cases v with
  | inr p => exact ⟨p.1,fun _ _ h => h⟩
  | inl x =>
    obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card
      (show x.2.val.card < (univ : Finset (Fin n)).card by simpa [x.2.property] using lt)
    refine ⟨i,?_⟩
    intro b s eq
    change x = (b,s) at eq
    subst x
    exact h

theorem lower (lt : k < n) (b : Bool) (U : Finset (Vertex n k)) (sub : side n k b ⊆ U) :
    k+1 ≤ gamma (closed (graph n k)) U := by
  obtain ⟨D,e,d⟩ := gamma_realized (self (graph n k)) U
  choose f hf using replace lt
  by_contra! small
  have sz : (D.image f).card ≤ k := card_image_le.trans (by omega)
  obtain ⟨T,inc,_,t⟩ := exists_subsuperset_card_eq (subset_univ _) sz
    (show k ≤ (univ : Finset (Fin n)).card by simp; omega)
  let s : Mask n k := ⟨T,t⟩
  obtain ⟨v,m,h⟩ := d (row b s) (sub (mem_image_of_mem _ (mem_univ s)))
  exact hf v b s h (inc (mem_image_of_mem _ m))

theorem rank (pos : 0 < k) (lt : k < n) :
    gamma (closed (graph n k)) univ = k+1 :=
  Nat.le_antisymm (upper pos lt) (lower lt false _ (subset_univ _))

theorem product {H : Type*} (lt : k < n) (J : SimpleGraph H) (R : Finset H) :
    (k+1) * gamma (closed J) R ≤ gamma (closed (graph n k □ J)) (univ ×ˢ R) := by
  refine separatedProduct _ _ (side n k false) (side n k true) _ (subset_univ _)
    (subset_univ _) ?_ _ (lower lt _ _ (fun _ h => h)) (lower lt _ _ (fun _ h => h)) _
  rw [eqSees]
  intro x m y t
  obtain ⟨s,_,rfl⟩ := mem_image.mp m
  obtain ⟨u,_,rfl⟩ := mem_image.mp t
  simp [row,sees]
end
end Relative.Dense
