import Relative.ReceptionWords
namespace Relative.Reception
open Bits AnchorTree Finset Static
open scoped Classical
noncomputable section

/-- Integer units of 1/d. Repeating a test set represents a larger weight. -/
def Fractional {I : Type} [Fintype I] (T : I → X → Prop) (d : ℕ) :=
  (∀ i, ∃ x, T i x) ∧ ∀ A, (forced real hit T A).card ≤ A.card * d

theorem attainable : Fractional (member tests) 8 := by
  refine ⟨positive,?_⟩
  intro A
  obtain ⟨i,lt,e⟩ := encodeMask A
  have c : wt i cost = A.card :=
    Bits.weight i providers flag A (List.nodup_finRange _) (List.toFinset_finRange _) e
  have u : wt i left = (forced real hit (member tests) A).card :=
    Bits.weight i (List.finRange 39) _ _ (List.nodup_finRange _) (List.toFinset_finRange _)
      (forceSpec tests lt e)
  have bound := card_le_univ (forced real hit (member tests) A)
  change _ ≤ 39 at bound
  by_contra! high
  have bad : sat i failure := by
    rw [failure,anySpec]
    refine ⟨A.card,by have u4 : A.card < 5 := by omega
                      exact (by decide : ∀ n : Fin 5, n.val ∈ [0,1,2,3,4]) ⟨A.card,u4⟩,?_⟩
    rw [conj,layersSpec lt,invert lt,geSpec lt,u,c]
    omega
  rw [feasible] at bad
  exact zero _ bad

theorem count (T : X → Prop) :
    8 ≤ (univ.filter (fun j => (∃ x, T x ∧ real x ∈ dual j) ∨
      (∀ x, T x → ∃ p ∈ dual j, hit p x))).card := by
  obtain ⟨i,h,e⟩ := realize 11 (fun j => if a : j < 11 then T ⟨j,a⟩ else False)
  have eq (x : X) : sat i (input 11 x.val) ↔ T x := by simp [e _ x.isLt,x.isLt]
  have spec (j) : sat i (receives (dual j)) ↔ (∃ x, T x ∧ real x ∈ dual j) ∨
      (∀ x, T x → ∃ p ∈ dual j, hit p x) := by
    simp only [receives,disj,anySpec,rows,List.mem_finRange,true_and,invert h]
    apply or_congr
    · apply exists_congr; intro x
      by_cases t : real x ∈ dual j <;> simp [t,eq]
    rw [not_exists]
    apply forall_congr'; intro x
    by_cases t : ∃ p ∈ dual j, hit p x <;> simp [t,eq]
  have z := (fullSpec 11 i).mpr h
  rw [← enough,layersSpec h] at z
  rw [← Bits.weight i (List.finRange 13) (fun j => receives (dual j)) _ (List.nodup_finRange _)
    (List.toFinset_finRange _) (fun j => by simp only [spec,mem_filter,mem_univ,true_and])]
  exact z

theorem optimal {I : Type} [Fintype I] (T : I → X → Prop) (d : ℕ)
    (ok : Fractional T d) : Fintype.card I * 8 ≤ 39 * d := by
  have total : ∑ j, (dual j).card = 39 := by
    rw [← List.toFinset_finRange 13,List.sum_toFinset _ (List.nodup_finRange _)]
    exact costSum
  calc
    _ = ∑ _ : I, 8 := by simp
    _ ≤ ∑ i : I, ∑ j, if i ∈ forced real hit T (dual j) then 1 else (0 : ℕ) := by
      apply monoSum
      intro i _
      rw [← sum_filter]
      simp only [sum_const,smul_eq_mul,Nat.mul_one]
      apply (count (T i)).trans
      apply card_le_card
      intro j m
      simp only [mem_filter,forced,mem_univ,true_and,Force] at *
      exact m
    _ = ∑ j, (forced real hit T (dual j)).card := by
      rw [swapSum]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp
    _ ≤ ∑ j, (dual j).card * d := monoSum (fun j _ => ok.2 (dual j))
    _ = _ := by rw [← sumTimes,total]

/-- Extension by arbitrary providers preserves the dual upper bound. -/
theorem inherited {I Q : Type} [Fintype I] (T : I → X → Prop) (d : ℕ)
    (inc : P → Q) (g : Q → X → Prop) (sub : ∀ p x, hit p x → g (inc p) x)
    (pos : ∀ i, ∃ x, T i x)
    (cap : ∀ B, (forced (fun x => inc (real x)) g T B).card ≤ B.card * d) :
    Fintype.card I * 8 ≤ 39 * d := by
  apply optimal T d
  refine ⟨pos,?_⟩
  intro A
  refine le_trans (card_le_card ?_) ((cap (A.image inc)).trans (Nat.mul_le_mul_right d card_image_le))
  intro i m
  simp only [forced,mem_filter,mem_univ,true_and,Force] at m ⊢
  rcases m with ⟨x,h,v⟩|h
  · exact .inl ⟨x,h,mem_image_of_mem _ v⟩
  right
  intro x t
  obtain ⟨p,v,e⟩ := h x t
  exact ⟨_,mem_image_of_mem _ v,sub p x e⟩
end
end Relative.Reception

namespace Relative.Reception
open Finset Static AnchorTree
open scoped Classical
noncomputable section

/-- A fixed horizontal and vertical budget as in profileLift yields a fractional
reception on the fibers of the tag, even for a general incidence relation. -/
theorem liftReception {U V L I : Type} [Fintype I] (row : U → V) (see : V → U → Prop)
    (serve : L → U → Prop) (rep : I → L) (tag : U → I)
    (rank : ∀ S : Finset L, (∀ x, ∃ p ∈ S, serve p x) → Fintype.card I ≤ S.card)
    (own : ∀ x, serve (rep (tag x)) x)
    (hor : V → Finset L) (vert : V → Finset I) (d : ℕ)
    (capacity : ∀ v, (hor v).card + (vert v).card ≤ d)
    (horizontal : ∀ v x, see v x → ∃ p ∈ hor v, serve p x)
    (vertical : ∀ x, tag x ∈ vert (row x)) :
    (∀ i, ∃ x, tag x = i) ∧
    ∀ A, (forced row see (fun i x => tag x = i) A).card ≤ A.card * d := by
  have cap (A : Finset V) :
      (forced row see (fun i x => tag x = i) A).card ≤ A.card * d := by
    let B := A.biUnion hor
    let T := A.biUnion vert
    let Ls := univ.filter fun i => ∀ x, tag x = i → ∃ p ∈ B, serve p x
    let E := univ \ Ls
    have cov : ∀ x, ∃ p ∈ B ∪ E.image rep, serve p x := by
      intro x
      by_cases z : tag x ∈ Ls
      · obtain ⟨p,h,q⟩ := (mem_filter.mp z).2 x rfl
        exact ⟨p,mem_union_left _ h,q⟩
      exact ⟨_,mem_union_right _ (mem_image_of_mem rep
        (show tag x ∈ E from mem_sdiff.mpr ⟨mem_univ _,z⟩)),own x⟩
    have pay : Ls.card ≤ B.card := by
      have h := (rank _ cov).trans (card_union_le _ _)
      have im : (E.image rep).card ≤ E.card := card_image_le
      have add : E.card + Ls.card = Fintype.card I :=
        (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
      omega
    have sub : forced row see (fun i x => tag x = i) A ⊆ Ls ∪ T := by
      intro i m
      rcases (mem_filter.mp m).2 with ⟨x,rfl,h⟩|h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,h,vertical x⟩)
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro x eq
      obtain ⟨v,a,b⟩ := h x eq
      obtain ⟨p,u,z⟩ := horizontal v x b
      exact ⟨p,mem_biUnion.mpr ⟨v,a,u⟩,z⟩
    calc
      _ ≤ Ls.card + T.card := (card_le_card sub).trans (card_union_le _ _)
      _ ≤ (∑ v ∈ A, (hor v).card) + ∑ v ∈ A, (vert v).card :=
        Nat.add_le_add (pay.trans card_biUnion_le) card_biUnion_le
      _ ≤ _ := by
        rw [← sum_add_distrib]
        exact (monoSum (s := A) (g := fun _ => d) fun v _ => capacity v).trans_eq (by simp)
  refine ⟨?_,cap⟩
  intro i
  by_contra! fail
  have m : i ∈ forced row see (fun i x => tag x = i) ∅ :=
    mem_filter.mpr ⟨mem_univ _,Or.inr fun x e => False.elim (fail x e)⟩
  have h := (card_pos.mpr ⟨i,m⟩).trans_le (cap ∅)
  simp at h

/-- No choice of auxiliary horizontal library or budget denominator in
this fixed profile scheme attains five on the base incidence system. -/
theorem liftLimit {L I : Type} [Fintype I]
    (serve : L → X → Prop) (rep : I → L) (tag : X → I)
    (rank : ∀ S : Finset L, (∀ x, ∃ p ∈ S, serve p x) → Fintype.card I ≤ S.card)
    (own : ∀ x, serve (rep (tag x)) x)
    (hor : P → Finset L) (vert : P → Finset I) (d : ℕ)
    (capacity : ∀ v, (hor v).card + (vert v).card ≤ d)
    (horizontal : ∀ v x, hit v x → ∃ p ∈ hor v, serve p x)
    (vertical : ∀ x, tag x ∈ vert (real x)) :
    Fintype.card I * 8 ≤ 39 * d :=
  optimal (fun i x => tag x = i) d
    (liftReception real hit serve rep tag rank own hor vert d capacity horizontal vertical)
end
end Relative.Reception
