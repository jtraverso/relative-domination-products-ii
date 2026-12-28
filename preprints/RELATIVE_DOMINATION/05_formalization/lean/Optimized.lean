import Middle
import RankFour
import Relative.CompactUpper
import Relative.SupportBound

namespace Relative
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V H Y : Type}

namespace System
open Saturation

/-- The one-column test. Exterior providers need not form a finite type. -/
def SingleColumn (F : System X9 Y) :=
  ∀ A : Finset X9, ∀ B : Finset Y,
    (∀ x, (∃ i ∈ A, F.f i x) ∨ ∃ j ∈ B, F.g j x) → 4 ≤ A.card + B.card

theorem nineCriterion (F : System X9 Y) (symm : ∀ i j, F.f i j → F.f j i) :
    F.Bound 4 ↔ SingleColumn F := by
  refine ⟨necessary F 4,?_⟩
  intro r
  let tr (v : X9 ⊕ Y) := univ.filter (Sum.elim F.f F.g v)
  let M : Frame X9 := (fun i => tr (.inl i),univ.filter (fun s => ∃ v, tr v = s))
  have mem (v) : tr v ∈ M.2 := mem_filter.mpr ⟨mem_univ _,v,rfl⟩
  have valid : Valid M := by
    refine ⟨fun i => mem_filter.mpr ⟨mem_univ _,F.refl i⟩,
      fun i j b => mem_filter.mpr ⟨mem_univ _,symm i j (mem_filter.mp b).2⟩,
      fun i => mem _,?_⟩
    intro S sub cover
    have rows (s : S) : ∃ v, tr v = s.val := (mem_filter.mp (sub s.property)).2
    choose v hv using rows
    let W := univ.image v
    have c : ∀ x, (∃ i ∈ W.toLeft, F.f i x) ∨ ∃ j ∈ W.toRight, F.g j x := by
      intro x
      obtain ⟨s,b,h⟩ := cover x trivial
      have t : x ∈ tr (v ⟨s,b⟩) := by rw [hv];exact h
      have m : v ⟨s,b⟩ ∈ W := mem_image_of_mem _ (mem_univ _)
      have u := (mem_filter.mp t).2
      cases e : v ⟨s,b⟩ with
      | inl i => rw [e] at m u;exact .inl ⟨_,mem_toLeft.mpr m,u⟩
      | inr j => rw [e] at m u;exact .inr ⟨_,mem_toRight.mpr m,u⟩
    have lo := r _ _ c
    rw [card_toLeft_add_card_toRight] at lo
    exact lo.trans (card_image_le.trans_eq (by simp))
  obtain ⟨N,le,sat⟩ := extend M valid
  have bound : (sys N sat.1).Bound 4 := by
    by_cases big : 3 ≤ (isolated N).card
    · exact threeIsolated sat big
    exact nine.mp claimNine N sat (by omega)
  exact F.inheritBound (sys M valid) 4 (fun _ _ h => mem_filter.mpr ⟨mem_univ _,h⟩)
    (fun j => .inr (tr (.inr j)))
    (fun _ _ h => ⟨mem _,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (inherit valid sat.1 le bound)
end System

namespace Four
/-- Both exterior exclusions and all criticality tests can be dropped. -/
theorem rankAlone (g : Y → X → Prop) (r : Rank g) : (sys g).Bound 4 := by
  have symmetry : ∀ i j : X, (base i).testBit j.val = true → (base j).testBit i.val = true := by decide +kernel
  apply (System.nineCriterion (sys g) symmetry).mpr
  intro A B cov
  by_contra! low
  have good (i : X) : base i ∈ real := (show ∀ i : X, base i ∈ real by decide +kernel) i
  obtain ⟨x,no,miss⟩ := r B (A.toList.map base) (by
    intro a b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
    exact good _) (by simp;omega)
  obtain ⟨i,m,h⟩ := (cov x).resolve_right no
  exact miss ⟨_,List.mem_map.mpr ⟨_,mem_toList.mpr m,rfl⟩,h⟩

theorem fourLimit (g : Y → X → Prop) {k : ℕ} (b : (sys g).Bound k) : k ≤ 4 := by
  let A : Finset X := {2,3,5,8}
  have cover : ∀ x : X, ∃ i ∈ A, (base i).testBit x.val = true := by unfold A;decide +kernel
  exact ((sys g).necessary k b A ∅ (fun x => .inl (cover x))).trans (by rw [card_empty,add_zero];unfold A;decide)

theorem rankIff (g : Y → X → Prop) : (sys g).Bound 4 ↔ Rank g := by
  refine ⟨?_,rankAlone g⟩
  intro b E l sub small
  by_contra! no
  have index : ∀ a ∈ real, ∃ i : X, base i = a := by decide +kernel
  have take (a : ℕ) : ∃ i : X, a ∈ l → base i = a := by
    by_cases d : a ∈ l
    · obtain ⟨i,t⟩ := index _ (sub a d)
      exact ⟨i,fun _ => t⟩
    exact ⟨0,fun t => (d t).elim⟩
  choose f hf using take
  have lo := (sys g).necessary 4 b (l.toFinset.image f) E (by
    intro x
    by_cases h : ∃ j ∈ E, g j x
    · exact .inr h
    obtain ⟨a,m,t⟩ := no x (by simpa using h)
    refine .inl ⟨_,mem_image_of_mem f (List.mem_toFinset.mpr m),?_⟩
    change (base (f a)).testBit x.val = true
    rw [hf a m];exact t)
  have le : (l.toFinset.image f).card ≤ l.length :=
    card_image_le.trans (List.toFinset_card_le (l:=l))
  omega
end Four

namespace Saturation

/-- Any nine witnesses of rank at least four suffice. Ambient graphs may
be infinite and the two target sets may have additional vertices. -/
theorem nineWitness (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (A : Finset V) (sub : A ⊆ U)
    (size : A.card = 9) (rank : 4 ≤ gamma (closed G) A) :
    4 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  let e : X9 ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_coe,size];rfl)
  let row (i : X9) := (e i).val
  let F : System X9 V :=
    ⟨fun i j => closed G (row i) (row j),fun v j => closed G v (row j),
      fun _ => self _ _⟩
  have b : F.Bound 4 := by
    apply (F.nineCriterion (fun _ _ => sym G _ _)).mpr
    intro P Q cover
    have d : Dominates (closed G) (P.image row ∪ Q) A := by
      intro u a
      obtain ⟨x,h⟩ := e.surjective ⟨u,a⟩
      have z : row x = u := congrArg Subtype.val h
      rw [← z]
      rcases cover x with ⟨i,t,f⟩|⟨v,t,f⟩
      · exact ⟨_,mem_union_left _ (mem_image_of_mem row t),f⟩
      exact ⟨_,mem_union_right _ t,f⟩
    exact rank.trans ((gamma_le d).trans ((card_union_le ..).trans
      (Nat.add_le_add card_image_le le_rfl)))
  let label (v : V) : X9 ⊕ V := if h : v ∈ A then .inl (e.symm ⟨v,h⟩) else .inr v
  apply System.representatives b G J U R label
  intro x
  refine ⟨row x,sub (e x).property,by simp [label,row,(e x).property],?_⟩
  intro v c
  unfold label
  split
  · rename_i h
    change closed G (e (e.symm ⟨v,h⟩)).val (row x)
    rw [e.apply_symm_apply]
    exact c
  exact c
end Saturation

namespace Compact
open Chip Input
/-- Even fractional covers by arbitrary rank-five libraries cost at least 36.
Weights are integer multiples of the reciprocal of a common denominator. -/
theorem fractional (Z : Type) [Fintype Z] (L : Z → List ℕ)
    (rank : ∀ z, RankFive (L z)) (w : Z → ℕ) (d : ℕ)
    (dom : ∀ ys ∈ entries, d ≤ ∑ z, if Down (L z) ys then w z else 0) :
    36 * d ≤ ∑ z, w z := by
  let f (i : Fin 36) (z : Z) := if Down (L z) (anchor i) then w z else 0
  have all (z : Z) : (∑ i, f i z) ≤ w z := by
    by_cases t : ∃ i, Down (L z) (anchor i)
    · obtain ⟨i,h⟩ := t
      have other (j : Fin 36) (_ : j ∈ univ) (n : j ≠ i) : f j z = 0 := by
        apply if_neg
        intro a
        rcases lt_or_gt_of_ne n with b|b
        · exact separate b _ (rank _) a h
        exact separate b _ (rank _) h a
      rw [sum_eq_single_of_mem i (mem_univ _) other]
      exact (if_pos h).le
    push Not at t
    simp [f,t]
  calc
    _ = ∑ _i : Fin 36, d := by simp
    _ ≤ ∑ i, ∑ z, f i z := monoSum (fun i _ => dom _ (listed i))
    _ = ∑ z, ∑ i, f i z := swapSum f
    _ ≤ _ := monoSum (fun z _ => all z)

theorem fiveLimit (ys : List ℕ) {k : ℕ} (b : (system ys).Bound k) : k ≤ 5 := by
  let B : Finset ℕ := {15,39,384,1040,576}
  have h : Input.Covers [] B := by unfold Input.Covers B;decide +kernel
  have le := (system ys).necessary k b ∅ B (by
    intro x
    obtain ⟨i,t,f⟩ := h.2 x
    exact .inr ⟨_,t,List.mem_append_left _ (by simpa using h.1 i t),f⟩)
  exact le.trans (by unfold B;decide +kernel)

theorem product (ys : List ℕ) (scope : ReducedScope ys) (r : RankFive ys)
    (G : SimpleGraph V) (J : SimpleGraph H) (U : Finset V) (R : Finset H)
    (label : V → X ⊕ ℕ)
    (rows : ∀ x, ∃ u ∈ U, label u = .inl x ∧
      ∀ v, closed G v u → Sum.elim (system ys).f (system ys).g (label v) x) :
    5 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.representatives ((criterion _ scope).1.mpr r) G J U R label rows
end Compact
end
end Relative
