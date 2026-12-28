import Relative.Product
namespace Relative.System
open Finset
open scoped Classical
variable {X Y Z : Type}
/-- Allows repeat traces and removal of a profile dominated by a real row. -/
theorem inheritBound (F : System X Y) (G : System X Z) (p : ℕ)
    (fg : ∀ i x, F.f i x → G.f i x)
    (map : Y → X ⊕ Z)
    (sub : ∀ j x, F.g j x → Sum.elim G.f G.g (map j) x)
    (ok : G.Bound p) : F.Bound p := by
  classical
  intro D cov
  letI := D.fin
  let K (v : D.H) := (D.B v).filter fun j => (map j).isLeft
  let L (v : D.H) := D.B v \ K v
  let U (v : D.H) := (K v).biUnion (fun j => (map j).elim singleton (fun _ => ∅))
  let T (v : D.H) := (L v).biUnion (fun j => (map j).elim (fun _ => ∅) singleton)
  let A (v : D.H) := D.A v ∪ U v
  let W : Stock X Z := ⟨D.H,D.fin,D.J,D.R,A,T⟩
  have save (v) : (A v).card + (T v).card ≤ (D.A v).card + (D.B v).card := by
    have a : (U v).card ≤ (K v).card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _j ∈ K v, 1 := monoSum (by intro j _;cases map j <;> simp)
        _ = _ := by simp
    have b : (T v).card ≤ (L v).card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _j ∈ L v, 1 := monoSum (by intro j _;cases map j <;> simp)
        _ = _ := by simp
    have eq : (L v).card + (K v).card = (D.B v).card :=
      card_sdiff_add_card_eq_card (filter_subset ..)
    have l : (A v).card ≤ (D.A v).card + (U v).card := card_union_le ..
    omega
  have cover : W.Cover G := by
    intro v r x
    rcases cov v r x with ⟨j,m,f⟩|⟨j,m,g⟩|⟨u,e,t⟩
    · exact .inl ⟨j,mem_union_left _ m,fg _ _ f⟩
    · have h := sub j x g
      cases k : map j with
      | inl i =>
        rw [k] at h
        have t : j ∈ K v := mem_filter.mpr ⟨m,by simp [k]⟩
        have b : i ∈ U v := mem_biUnion.mpr ⟨j,t,by simp [k]⟩
        exact .inl ⟨i,mem_union_right _ b,h⟩
      | inr i =>
        rw [k] at h
        have t : j ∈ L v := mem_sdiff.mpr ⟨m,by simp [K,k]⟩
        have b : i ∈ T v := mem_biUnion.mpr ⟨j,t,by simp [k]⟩
        exact .inr (.inl ⟨i,b,h⟩)
    · exact .inr (.inr ⟨u,e,mem_union_left _ t⟩)
  refine (ok W cover).trans ?_
  have total := monoSum (s := univ) fun v _ => save v
  rw [sum_add_distrib,sum_add_distrib] at total
  exact total

/-- Necessity is witnessed by the one-point right graph. -/
theorem necessary (F : System X Y) (p : ℕ) (h : F.Bound p) (A : Finset X) (B : Finset Y)
    (all : ∀ x, (∃ i ∈ A, F.f i x) ∨ (∃ j ∈ B, F.g j x)) :
    p ≤ A.card + B.card := by
  let J : SimpleGraph Unit := ⊥
  let D : Stock X Y := ⟨Unit,inferInstance,J,univ,fun _ => A,fun _ => B⟩
  have c : D.Cover F := fun _ _ x => (all x).elim Or.inl (fun e => .inr (.inl e))
  obtain ⟨S,e,g⟩ := gamma_realized (self J) univ
  obtain ⟨u,hu,_⟩ := g () (mem_univ _)
  have k : 0 < gamma (closed J) univ := e ▸ card_pos.mpr ⟨u,hu⟩
  exact ((Nat.le_mul_of_pos_right p k).trans (h D c)).trans_eq (by simp [D,Stock.cost,Stock.count])
end Relative.System
