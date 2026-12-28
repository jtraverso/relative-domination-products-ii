import Relative.Basic

namespace Relative
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V H : Type*}

def charge (G : SimpleGraph V) (A : Finset V) (R : Finset H) (o : V × H) : ℕ :=
  (if o.2 ∈ R ∧ ∃ a ∈ A, closed G o.1 a then 1 else 0) +
  (if o.1 ∈ A then 1 else 0)

/-- A target block charges for horizontal service only at requested columns,
and for vertical service only on its own rows. -/
theorem blockCost (G : SimpleGraph V) (J : SimpleGraph H)
    (A U : Finset V) (sub : A ⊆ U) (R : Finset H) (D : Finset (V × H))
    (dom : Dominates (closed (G □ J)) D (U ×ˢ R)) :
    gamma (closed G) A * gamma (closed J) R ≤ ∑ o ∈ D, charge G A R o := by
  obtain ⟨C,r,cov⟩ := gamma_realized (self G) A
  have sel : ∀ x : V, ∃ c, x ∈ A → c ∈ C ∧ closed G c x := by
    intro x
    by_cases a : x ∈ A
    · obtain ⟨c,m,e⟩ := cov x a
      exact ⟨c,fun _ => ⟨m,e⟩⟩
    exact ⟨x,fun m => (a m).elim⟩
  choose tag own using sel
  let S := R ∪ D.image Prod.snd
  let F (z : H) := D.filter (fun o => o.2 = z)
  let P (o : V × H) := o.2 ∈ R ∧ ∃ a ∈ A, closed G o.1 a
  let B (z : H) := ((F z).filter P).image Prod.fst
  let T (z : H) := ((F z).filter fun o => o.1 ∈ A).image fun o => tag o.1
  let L (z : H) := C.filter fun c => ∀ x ∈ A, tag x = c → ∃ v ∈ B z, closed G v x
  have pay (z : H) : (L z).card ≤ (B z).card := by
    have all : Dominates (closed G) (B z ∪ (C \ L z)) A := by
      intro x m
      by_cases t : tag x ∈ L z
      · obtain ⟨v,l,e⟩ := (mem_filter.mp t).2 x m rfl
        exact ⟨v,mem_union_left _ l,e⟩
      exact ⟨_,mem_union_right _ (mem_sdiff.mpr ⟨(own x m).1,t⟩),(own x m).2⟩
    have b := (gamma_le all).trans (card_union_le _ _)
    have h := card_sdiff_add_card_eq_card (show L z ⊆ C from filter_subset _ _)
    omega
  have cover (c) (m : c ∈ C) :
      gamma (closed J) R ≤ (S.filter fun z => c ∈ L z ∪ T z).card := by
    apply gamma_le
    intro h hr
    by_cases b : c ∈ L h
    · exact ⟨h,mem_filter.mpr ⟨mem_union_left _ hr,mem_union_left _ b⟩,self J h⟩
    by_contra fail
    apply b
    refine mem_filter.mpr ⟨m,?_⟩
    intro x a eq
    obtain ⟨⟨v,z⟩,ho,hv⟩ := dom (x,h) (mem_product.mpr ⟨sub a,hr⟩)
    rcases (cell G J v x z h).mp hv with ⟨rfl,g⟩|⟨j,rfl⟩
    · exact ⟨v,mem_image_of_mem Prod.fst (show (v,z) ∈ (F z).filter P from
        mem_filter.mpr ⟨mem_filter.mpr ⟨ho,rfl⟩,hr,x,a,g⟩),g⟩
    · have mt : c ∈ T z := mem_image.mpr ⟨(v,z),mem_filter.mpr
        ⟨mem_filter.mpr ⟨ho,rfl⟩,a⟩,eq⟩
      exact (fail ⟨z,mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem Prod.snd ho),
        mem_union_right _ mt⟩,j⟩).elim
  calc
    _ = ∑ _c ∈ C, gamma (closed J) R := by simp [r]
    _ ≤ ∑ c ∈ C, ∑ z ∈ S, if c ∈ L z ∪ T z then 1 else (0 : ℕ) := by
      apply monoSum
      intro c m
      rw [← sum_filter]
      simpa using cover c m
    _ ≤ ∑ z ∈ S, ∑ o ∈ F z, charge G A R o := by
      rw [swapSum]
      apply monoSum
      intro z _
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, Nat.mul_one]
      have sub' : (C.filter fun c => c ∈ L z ∪ T z) ⊆ L z ∪ T z :=
        fun _ h => (mem_filter.mp h).2
      refine (card_le_card sub').trans ((card_union_le _ _).trans ?_)
      simp only [charge, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      exact Nat.add_le_add ((pay z).trans card_image_le) card_image_le
    _ = _ := sum_fiberwise_of_maps_to (g := Prod.snd)
      (fun _ m => mem_union_right _ (mem_image_of_mem Prod.snd m)) _

/-- The blocks may overlap. An integer weight can also encode a rational
weight after clearing a common denominator. -/
theorem weightedBlocks {I : Type*} (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (D : Finset (V × H))
    (dom : Dominates (closed (G □ J)) D (U ×ˢ R))
    (s : Finset I) (A : I → Finset V) (w : I → ℕ) (d : ℕ)
    (sub : ∀ i ∈ s, A i ⊆ U)
    (cap : ∀ o ∈ D, ∑ i ∈ s, charge G (A i) R o * w i ≤ d) :
    (∑ i ∈ s, gamma (closed G) (A i) * w i) * gamma (closed J) R ≤ D.card * d := by
  rw [sumTimes]
  calc
    _ ≤ ∑ i ∈ s, ∑ o ∈ D, charge G (A i) R o * w i := by
      apply monoSum
      intro i m
      rw [← sumTimes,Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (blockCost G J _ U (sub i m) R D dom)
    _ ≤ _ := by
      rw [swapSum]
      exact (monoSum cap).trans_eq (by simp)

/-- Two separated blocks. A center outside the target columns pays at most once. -/
theorem separatedCost (G : SimpleGraph V) (J : SimpleGraph H)
    (A B U : Finset V) (a : A ⊆ U) (b : B ⊆ U)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ closed G x y)
    (R : Finset H) (D : Finset (V × H)) (dom : Dominates (closed (G □ J)) D (U ×ˢ R)) :
    (gamma (closed G) A + gamma (closed G) B) * gamma (closed J) R +
      (D.filter fun o => o.2 ∉ R).card ≤ D.card * 2 := by
  have cap (o : V × H) : charge G A R o + charge G B R o +
      (if o.2 ∉ R then 1 else 0) ≤ 2 := by
    have h1 : o.1 ∈ A → ¬ ∃ y ∈ B, closed G o.1 y := by
      rintro m ⟨y,t,e⟩
      exact sep _ m _ t e
    have h2 : o.1 ∈ B → ¬ ∃ x ∈ A, closed G o.1 x := by
      rintro m ⟨x,t,e⟩
      exact sep _ t _ m (sym _ _ _ e)
    have dis : o.1 ∈ A → o.1 ∉ B := fun m t => sep _ m _ t (self _ _)
    unfold charge
    by_cases m : o.1 ∈ A
    · simp only [m,dis m,h1 m,and_false,if_false,if_true]
      split_ifs <;> first | omega | tauto
    by_cases t : o.1 ∈ B
    · simp only [m,t,h2 t,and_false,if_false,if_true]
      split_ifs <;> first | omega | tauto
    simp only [m,t,if_false]
    split_ifs <;> first | omega | tauto
  rw [Nat.add_mul]
  refine (Nat.add_le_add (Nat.add_le_add (blockCost G J A U a R D dom) (blockCost G J B U b R D dom)) (Nat.le_refl _)).trans ?_
  rw [← sum_add_distrib]
  have l := monoSum (s := D) (g := fun _ => 2) (fun o _ => cap o)
  rw [sum_add_distrib,← sum_filter] at l
  simpa using l

theorem separatedProduct (G : SimpleGraph V) (J : SimpleGraph H)
    (A B U : Finset V) (a : A ⊆ U) (b : B ⊆ U)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ closed G x y)
    (r : ℕ) (ra : r ≤ gamma (closed G) A) (rb : r ≤ gamma (closed G) B)
    (R : Finset H) :
    r * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  obtain ⟨D,e,h⟩ := gamma_realized (self (G □ J)) (U ×ˢ R)
  have t := separatedCost G J A B U a b sep R D h
  have q := Nat.mul_le_mul_right (gamma (closed J) R) (Nat.add_le_add ra rb)
  rw [Nat.add_mul] at q
  omega
end
end Relative
