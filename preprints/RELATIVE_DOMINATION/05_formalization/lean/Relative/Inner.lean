import Relative.Focus
namespace Relative.Inner
open Finset Three Saturation Absorb Focus
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {U : Finset X} {c : X → C}

/-- A protected row need only stay inside its block.
The supplier can cover more than the protected row does. -/
structure Data (F : Frame X) (U : Finset X) (c : X → C) : Prop where
  main : ∃ s ∈ F.2, ∀ y ∈ U, c y = 0 → y ∈ s
  row : ∃ z ∈ U, c z = 0
  complete : ∀ i ∈ U, c i ≠ 0 → ∀ y ∈ U, c y = c i → y ∈ F.1 i
  incomplete : ∀ i ∈ U, c i = 0 → ∀ k, k ≠ 0 → ∃ y ∈ U, c y = k ∧ y ∉ F.1 i

variable (h : Valid F) (p : Data F U c) (r : Rank F.2 3 (fun z => z ∈ U))
variable (W : Stock X (Finset X))
include h p r
theorem charge (v : W.H) : (base F U c W v).card ≤ w W v := by
  unfold base
  split
  next t => exact (card_insert_le ..).trans t
  let A := good F U c W v
  obtain ⟨z,t,f⟩ := p.row
  have supply : ∀ k, ∃ s ∈ F.2, ∀ y ∈ U, c y = k → y ∈ s := by
    intro k
    by_cases a : k = 0
    · rw [a];exact p.main
    obtain ⟨u,b,e,_⟩ := p.incomplete _ t f k a
    exact ⟨_,h.2.2.1 u,fun y m d =>
      p.complete _ b (e.trans_ne a) _ m (d.trans e.symm)⟩
  choose s m e using supply
  let B := univ \ A
  let L := (W.A v).image F.1 ∪ (W.B v).filter (· ∈ F.2)
  have a := r (L ∪ B.image s) (by
    intro u b
    rcases mem_union.mp b with q|q
    · rcases mem_union.mp q with l|l
      · obtain ⟨i,_,rfl⟩ := mem_image.mp l;exact h.2.2.1 _
      exact (mem_filter.mp l).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp q
    exact m i) (by
      intro y l
      by_cases b : c y ∈ A
      · rcases (mem_filter.mp b).2 y l rfl with ⟨i,u,d⟩|⟨i,u,o,d⟩
        · exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ u)),d⟩
        exact ⟨_,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨u,o⟩)),d⟩
      exact ⟨_,mem_union_right _ (mem_image_of_mem s (show c y ∈ B from
        mem_sdiff.mpr ⟨mem_univ _,b⟩)),e _ y l rfl⟩)
  have l : L.card ≤ w W v :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
  have q := a.trans ((card_union_le ..).trans (Nat.add_le_add l card_image_le))
  have u : B.card + A.card = 3 := (card_sdiff_add_card_eq_card (subset_univ _)).trans
    (by simp [C])
  change A.card ≤ _
  omega

omit h r in
theorem allOther (v : W.H) (b : 0 ∉ base F U c W v)
    {i} (a : i ∈ W.A v) (m : i ∈ U) (e : c i = 0) :
    w W v = 2 ∧ good F U c W v = univ.erase 0 := by
  have d : w W v ≤ (good F U c W v).card :=
    Nat.le_of_not_lt fun l => b (by simp [base,l])
  have z : 0 ∉ good F U c W v := fun q => b (inner W v q)
  have sub : good F U c W v ⊆ univ.erase 0 := by
    intro x q
    exact mem_erase.mpr ⟨fun t => z (t ▸ q),mem_univ _⟩
  have l : (univ.erase (0 : C)).card = 2 := by simp [C]
  have two : 2 ≤ w W v := by
    by_contra! lt
    have j := card_pos.mpr (show (W.A v).Nonempty from ⟨i,a⟩)
    unfold w at d lt
    have no : W.B v = ∅ := card_eq_zero.mp (by omega)
    have ar := (eq_of_subset_of_card_le (singleton_subset_iff.mpr a)
      (by rw [card_singleton];omega)).symm
    obtain ⟨k,t⟩ := card_pos.mp (show 0 < (good F U c W v).card by omega)
    obtain ⟨y,u,g,f⟩ := p.incomplete i m e k (fun q => z (q ▸ t))
    have y' := (mem_filter.mp t).2 y u g
    simp [Hit,ar,no,f] at y'
  have le := card_le_card sub
  exact ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩

theorem protect (v : W.H) {z} (l : z ∈ U) (g : ∀ y ∈ U, y ∈ F.1 z → c y = 0)
    (d : z ∈ W.A v) : 0 ∈ base F U c W v := by
  by_contra b
  obtain ⟨wt,eq⟩ := allOther p W v b d l (g _ l (h.1 _))
  obtain ⟨s,u,fill⟩ := p.main
  let f (j : X) := if j = z then s else F.1 j
  obtain ⟨y,m,n,o⟩ := Three.hole W r v wt f (by
    intro i;unfold f;split;exact u;exact h.2.2.1 _)
  have ne : c y ≠ 0 := fun t => n z d (by simp [f,fill y m t])
  have goodY : c y ∈ good F U c W v := by
    rw [eq];exact mem_erase.mpr ⟨ne,mem_univ _⟩
  rcases (mem_filter.mp goodY).2 y m rfl with ⟨j,a,q⟩|⟨t,a,j,q⟩
  · by_cases e : j = z
    · subst j;exact ne (g _ m q)
    exact n j a (by simp [f,e,q])
  exact o t a j q

theorem applyRule (center : ∃ z ∈ U, ∀ y ∈ U, y ∈ F.1 z → c y = 0) : Target F U := by
  intro W cov
  letI := W.fin
  change _ ≤ (∑ v, (W.A v).card) + ∑ v, (W.B v).card
  rw [← sum_add_distrib]
  have source v (m : v ∈ W.R) y (t : y ∈ U) :
      Hit F W v y ∨ ∃ u, W.J.Adj v u ∧ y ∈ W.A u := by
    rcases cov v m y t with a|a|a
    · exact .inl (.inl a)
    · exact .inl (.inr a)
    exact .inr a
  have absent v (m : v ∈ W.R) k (b : k ∉ base F U c W v) :
      ∃ u, W.J.Adj v u ∧ ∃ i ∈ W.A u, i ∈ U ∧ c i = k := by
    by_contra fail
    apply b
    refine inner W _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    intro i t a
    exact (source _ m i t).resolve_right (fun ⟨u,e,r⟩ => fail ⟨u,e,i,r,t,a⟩)
  refine reassign W.J W.R 0 (base F U c W) (occ U c W) (w W) (charge h p r W) ?_ ?_ ?_
  · intro v k a
    obtain ⟨i,t,rfl⟩ := mem_image.mp a
    obtain ⟨j,u,d⟩ := mem_filter.mp t
    exact inner W _ (mem_filter.mpr ⟨mem_univ _,fun y l b =>
      .inl ⟨i,j,p.complete _ u d _ l b⟩⟩)
  · intro v m k q b
    obtain ⟨u,e,i,j,t,rfl⟩ := absent v m k b
    exact ⟨u,e,mem_image_of_mem _ (mem_filter.mpr ⟨j,t,q⟩)⟩
  intro v m n
  obtain ⟨u,e,i,j,t,ci⟩ := absent v m 0 (n v (self _ _))
  have q := (allOther p W u (n _ (.inr (W.J.symm e))) j t ci).2
  refine ⟨?_,u,e,fun k ne => inner W u (by rw [q];exact mem_erase.mpr ⟨ne,mem_univ _⟩)⟩
  obtain ⟨z,l,g⟩ := center
  have hit : Hit F W v z := by
    refine (source v m z l).resolve_right ?_
    rintro ⟨a,b,d⟩
    exact n a (.inr (W.J.symm b)) (protect h p r W a l g d)
  let E := (W.A v).filter (fun a => a ∈ U ∧ c a ≠ 0)
  have le : (occ U c W v).card ≤ E.card := card_image_le
  have sub : E ⊆ W.A v := filter_subset ..
  unfold w
  rcases hit with ⟨a,b,d⟩|⟨a,b,_⟩
  · have no : a ∉ E := by
      intro r'
      obtain ⟨_,s,q⟩ := mem_filter.mp r'
      exact q (g _ s (h.2.1 _ _ d))
    have lt := card_lt_card (show E ⊂ W.A v from ⟨sub,fun z' => no (z' b)⟩)
    omega
  have a' := card_pos.mpr (show (W.B v).Nonempty from ⟨a,b⟩)
  have b' := card_le_card sub
  omega
end
end Relative.Inner
