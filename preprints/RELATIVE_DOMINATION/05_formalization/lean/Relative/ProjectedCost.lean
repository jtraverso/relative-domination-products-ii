import Relative.SupportBound
namespace Relative.System
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X Y H : Type} [Fintype X] {p : ℕ}

def supplied (F : System X Y) (J : SimpleGraph H) (Q : Finset ((X ⊕ Y) × H))
    (x : X) (h : H) : Prop :=
  (∃ i, (i,h) ∈ Q ∧ Sum.elim F.f F.g i x) ∨ ∃ z, J.Adj h z ∧ (.inl x,z) ∈ Q

def holes (F : System X Y) (J : SimpleGraph H) (R : Finset H)
    (Q : Finset ((X ⊕ Y) × H)) (x : X) :=
  R.filter fun h => ¬ F.supplied J Q x h

def repairCost (F : System X Y) (J : SimpleGraph H) (R : Finset H)
    (Q : Finset ((X ⊕ Y) × H)) :=
  ∑ x, gamma (closed J) (F.holes J R Q x)

/-- The projection may leave holes. Count only distinct labeled positions.
The right factor can have vertices outside the finite support. -/
theorem repaired {F : System X Y} (ok : F.Bound p) (J : SimpleGraph H)
    (R : Finset H) (Q : Finset ((X ⊕ Y) × H)) :
    p * gamma (closed J) R ≤ Q.card + F.repairCost J R Q := by
  choose B cost cover using fun x => gamma_realized (self J) (F.holes J R Q x)
  let tag (x : X) (h : H) : (X ⊕ Y) × H := (.inl x,h)
  let W := univ.biUnion fun x => (B x).image (tag x)
  have pay : W.card ≤ F.repairCost J R Q := by
    apply card_biUnion_le.trans
    exact monoSum fun x _ => card_image_le.trans_eq (cost x)
  refine le_trans ?_ ((card_union_le Q W).trans (Nat.add_le_add (Nat.le_refl _) pay))
  apply supportBound ok
  intro h r x
  by_cases b : F.supplied J Q x h
  · rcases b with ⟨i,t,g⟩|⟨z,e,t⟩
    · exact .inl ⟨i,mem_union_left _ t,g⟩
    exact .inr ⟨z,e,mem_union_left _ t⟩
  obtain ⟨z,m,c⟩ := cover x h (mem_filter.mpr ⟨r,b⟩)
  have add : (.inl x,z) ∈ Q ∪ W := mem_union_right _ (mem_biUnion.mpr
    ⟨x,mem_univ _,mem_image_of_mem (tag x) m⟩)
  rcases c with rfl|e
  · exact .inl ⟨.inl x,add,F.refl x⟩
  exact .inr ⟨z,J.symm e,add⟩

/-- Free choice of extra horizontal profiles before rowwise repair.
Their vertical service is also retained. -/
theorem compensated {F : System X Y} (ok : F.Bound p) (J : SimpleGraph H)
    (R : Finset H) (Q W : Finset ((X ⊕ Y) × H)) (budget : ℕ)
    (paid : (Q ∪ W).card + F.repairCost J R (Q ∪ W) ≤ budget) :
    p * gamma (closed J) R ≤ budget :=
  (repaired ok J R _).trans paid

end
end Relative.System
