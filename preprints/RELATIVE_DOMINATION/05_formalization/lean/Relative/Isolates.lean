import Relative.Saturation
namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X}

def seen (I : Finset X) (L : Finset (Finset X)) :=
  I.filter (fun x => ∃ s ∈ L, x ∈ s)

theorem seenBound (h : Saturated F) {I : Finset X} (isoI : I ⊆ isolated F)
    {L : Finset (Finset X)} (sub : L ⊆ F.2) : (seen I L).card ≤ L.card := by
  have m : seen I L ⊆ L.biUnion (fun s => s ∩ isolated F) := by
    intro x p
    obtain ⟨a,s,u,v⟩ := mem_filter.mp p
    exact mem_biUnion.mpr ⟨s,u,mem_inter.mpr ⟨v,isoI a⟩⟩
  exact (card_le_card m).trans (card_biUnion_le.trans (by
    simpa using (monoSum (s := L) (g := fun _ => 1)
      (f := fun s => (s ∩ isolated F).card) (fun s a => separate h s (sub a)))))

def extra (I a : Finset X) (L : Finset (Finset X)) :=
  (∃ x ∈ a, x ∉ I) ∨ Covers L (fun x => x ∉ I)

theorem account (h : Saturated F) {I : Finset X} (isoI : I ⊆ isolated F) (size : I.card = 3)
    (a : Finset X) {L : Finset (Finset X)} (sub : L ⊆ F.2)
    (actual : ∀ x ∈ a, F.1 x ∈ L) :
    (seen I L).card + (if extra I a L then 1 else 0) ≤ L.card := by
  split
  next t =>
    rcases t with ⟨x,m,n⟩|c
    · have p : seen I L ⊆ seen I (L.erase (F.1 x)) := by
        intro y u
        obtain ⟨k,s,b,d⟩ := mem_filter.mp u
        refine mem_filter.mpr ⟨k,s,mem_erase.mpr ⟨?_,b⟩,d⟩
        intro e
        subst s
        have r := h.1.2.1 _ _ d
        rw [iso _ (isoI k)] at r
        exact n ((mem_singleton.mp r).symm ▸ k)
      have l := (card_le_card p).trans (seenBound h isoI ((erase_subset _ _).trans sub))
      exact (Nat.add_le_add_right l 1).trans_eq (card_erase_add_one (actual x m))
    · let U := I \ seen I L
      have bound := h.1.2.2.2 (L ∪ U.image F.1) (by
        refine union_subset sub ?_
        intro s m
        obtain ⟨x,_,rfl⟩ := mem_image.mp m
        exact h.1.2.2.1 _) (by
          intro x _
          by_cases z : x ∈ I
          · by_cases v : x ∈ seen I L
            · obtain ⟨s,b,d⟩ := (mem_filter.mp v).2
              exact ⟨s,mem_union_left _ b,d⟩
            exact ⟨_,mem_union_right _ (mem_image_of_mem F.1 (show x ∈ U from
              mem_sdiff.mpr ⟨z,v⟩)),h.1.1 _⟩
          obtain ⟨s,b,d⟩ := c x z
          exact ⟨s,mem_union_left _ b,d⟩)
      have k := bound.trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
      have e : U.card + (seen I L).card = I.card := card_sdiff_add_card_eq_card (filter_subset ..)
      omega
  next => simpa using seenBound h isoI sub

/-- The fourth projection uses a real row outside the three anchors,
or a column already covering every row outside them. -/
theorem threeIsolated (h : Saturated F) (many : 3 ≤ (isolated F).card) :
    (sys F h.1).Bound 4 := by
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq many
  intro D cov
  letI := D.fin
  let L (v : D.H) := (D.A v).image F.1 ∪ ((D.B v).filter fun a => a ∈ F.2)
  let T (v : D.H) := seen I (L v)
  let E := univ.filter (fun v => extra I (D.A v) (L v))
  have real (v) (x) (u : x ∈ D.A v) : F.1 x ∈ L v :=
    mem_union_left _ (mem_image_of_mem _ u)
  have localCost (v) : (T v).card + (if v ∈ E then 1 else 0) ≤
      (D.A v).card + (D.B v).card := by
    have ok : L v ⊆ F.2 := by
      intro s m
      rcases mem_union.mp m with t|t
      · obtain ⟨x,_,rfl⟩ := mem_image.mp t;exact h.1.2.2.1 _
      exact (mem_filter.mp t).2
    simp only [E,mem_filter,mem_univ,true_and]
    exact (account h sub size _ ok (real v)).trans
      ((card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..)))
  have reach (v) (m : v ∈ D.R) (x) :
      (∃ s ∈ L v, x ∈ s) ∨ ∃ u, D.J.Adj v u ∧ x ∈ D.A u := by
    rcases cov v m x with ⟨y,t,p⟩|⟨z,t,p⟩|t
    · exact .inl ⟨_,real v y t,p⟩
    · exact .inl ⟨z,mem_union_right _ (mem_filter.mpr ⟨t,p.1⟩),p.2⟩
    exact .inr t
  let k := gamma (closed D.J) D.R
  have bonus : k ≤ E.card := by
    apply gamma_le
    intro v m
    by_cases t : Covers (L v) (fun x => x ∉ I)
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,.inr t⟩,self _ _⟩
    unfold Covers at t
    push Not at t
    obtain ⟨x,o,n⟩ := t
    obtain ⟨u,e,d⟩ := (reach v m x).resolve_left (fun ⟨s,p,b⟩ => n s p b)
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,.inl ⟨x,d,o⟩⟩,.inr (D.J.symm e)⟩
  have pc (x) (m : x ∈ I) : k ≤ ∑ v : D.H, if x ∈ T v then 1 else 0 := by
    rw [← sum_filter];simp only [sum_const,smul_eq_mul,mul_one]
    apply gamma_le
    intro v t
    rcases reach v t x with p|⟨u,e,d⟩
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨m,p⟩⟩,self _ _⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨m,_,real u _ d,h.1.1 x⟩⟩,
      .inr (D.J.symm e)⟩
  have total : 3*k ≤ ∑ v : D.H, (T v).card := by
    have r := monoSum pc
    rw [swapSum] at r
    simp only [sum_const,size,smul_eq_mul] at r
    refine r.trans (monoSum fun v _ => ?_)
    rw [← sum_filter];simp only [sum_const,smul_eq_mul,mul_one]
    exact card_le_card fun _ b => (mem_filter.mp b).2
  have paid := monoSum (s := univ) (fun v _ => localCost v)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at paid
  simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at paid
  change 4*k ≤ (∑ v : D.H, (D.A v).card) + ∑ v : D.H, (D.B v).card
  omega
end
end Relative.Saturation
