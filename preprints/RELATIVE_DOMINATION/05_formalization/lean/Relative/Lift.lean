import Relative.Basic
namespace Relative
open Finset SimpleGraph
variable {V X P C H : Type*} [Fintype C] [Fintype H]

/-- Horizontal profiles and vertical color transmissions share a single budget.
There is no restriction on which targets in the right factor are requested. -/
theorem profileLift (G : SimpleGraph V) (J : SimpleGraph H) (R : Finset H)
    (row : X → V) (hit : P → X → Prop) (rep : C → P) (tag : X → C)
    (rank : ∀ S : Finset P, (∀ x, ∃ y ∈ S, hit y x) → Fintype.card C ≤ S.card)
    (own : ∀ x, hit (rep (tag x)) x)
    (hor : V → Finset P) (vert : V → Finset C) (d : ℕ)
    (capacity : ∀ v, (hor v).card + (vert v).card ≤ d)
    (horizontal : ∀ v x, closed G v (row x) → ∃ p ∈ hor v, hit p x)
    (vertical : ∀ x, tag x ∈ vert (row x))
    (D : Finset (V × H))
    (served : ∀ x, ∀ h ∈ R, ∃ o ∈ D, closed (G □ J) o (row x,h)) :
    Fintype.card C * gamma (closed J) R ≤ D.card * d := by
  classical
  let A (h : H) := D.filter (fun o => o.2 = h)
  let B (h : H) := (A h).biUnion fun o => hor o.1
  let T (h : H) := (A h).biUnion fun o => vert o.1
  let L (h : H) := univ.filter fun c => ∀ x, tag x = c → ∃ p ∈ B h, hit p x
  have pay (h : H) : (L h).card ≤ (B h).card := by
    let E := univ \ L h
    have all : ∀ x, ∃ y ∈ B h ∪ E.image rep, hit y x := by
      intro x
      by_cases t : tag x ∈ L h
      · obtain ⟨p,hp,q⟩ := (mem_filter.mp t).2 x rfl
        exact ⟨p,mem_union_left _ hp,q⟩
      · exact ⟨_,mem_union_right _ (mem_image_of_mem rep
          (show tag x ∈ E from mem_sdiff.mpr ⟨mem_univ _,t⟩)),own x⟩
    have aux := (rank _ all).trans (card_union_le _ _)
    have im : (E.image rep).card ≤ E.card := card_image_le
    have sub : E.card + (L h).card = Fintype.card C :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
    omega
  have cost (h : H) : (L h ∪ T h).card ≤ (A h).card * d := by
    calc
      _ ≤ (L h).card + (T h).card := card_union_le _ _
      _ ≤ (∑ o ∈ A h, (hor o.1).card) + ∑ o ∈ A h, (vert o.1).card :=
        Nat.add_le_add ((pay h).trans card_biUnion_le) card_biUnion_le
      _ ≤ _ := by
        rw [← sum_add_distrib]
        exact (monoSum (s := A h) (g := fun _ => d) fun o _ => capacity o.1).trans_eq (by simp)
  have dom (c : C) (h : H) (hr : h ∈ R) :
      ∃ z, c ∈ L z ∪ T z ∧ closed J z h := by
    by_cases b : c ∈ L h
    · exact ⟨h,mem_union_left _ b,self J h⟩
    by_contra fail
    apply b
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x eq
    obtain ⟨⟨v,z⟩,ho,hv⟩ := served x h hr
    rcases (cell G J v (row x) z h).mp hv with ⟨rfl,hg⟩|⟨j,rfl⟩
    · obtain ⟨p,hp,f⟩ := horizontal _ _ hg
      exact ⟨p,mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨ho,rfl⟩,hp⟩,f⟩
    · exact False.elim (fail ⟨z,mem_union_right _ (mem_biUnion.mpr
        ⟨_,mem_filter.mpr ⟨ho,rfl⟩,eq ▸ vertical x⟩),j⟩)
  have eq : D.card = ∑ h, (A h).card :=
    card_eq_sum_card_fiberwise (f := Prod.snd) fun _ _ => mem_univ _
  exact (countPalettes R (fun h => L h ∪ T h) dom).trans <|
    (monoSum (s := univ) fun h _ => cost h).trans_eq (by rw [← sumTimes,← eq])

end Relative
