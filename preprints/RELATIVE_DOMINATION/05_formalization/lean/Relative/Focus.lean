import Relative.SeparateTail
namespace Relative.Focus
open Finset Saturation Three Absorb
open scoped Classical
noncomputable section

/-- All tight suppliers of the distinguished color display every other color.
A chosen receiver can discard every unoccupied color at once. -/
theorem reassign {H K : Type} [Fintype H] [Fintype K] [DecidableEq K]
    (J : SimpleGraph H) (R : Finset H) (z : K) (P O : H → Finset K) (cost : H → ℕ)
    (le : ∀ v, (P v).card ≤ cost v) (sub : ∀ v, O v ⊆ P v)
    (ordinary : ∀ v ∈ R, ∀ k, k ≠ z → k ∉ P v → ∃ u, J.Adj v u ∧ k ∈ O u)
    (move : ∀ v ∈ R, (∀ u, closed J u v → z ∉ P u) →
      (O v).card < cost v ∧ ∃ u, J.Adj v u ∧ ∀ k, k ≠ z → k ∈ P u) :
    Fintype.card K * gamma (closed J) R ≤ ∑ v, cost v := by
  let N := R.filter fun v => ∀ u, closed J u v → z ∉ P u
  obtain ⟨I,s,i,d⟩ := Binary.independent J N
  let Q v := if v ∈ I then insert z (O v) else P v
  have aux v (t : v ∈ I) := move v (mem_filter.mp (s t)).1 (mem_filter.mp (s t)).2
  have paid (v) : (Q v).card ≤ cost v := by
    unfold Q
    split
    next t => exact (card_insert_le ..).trans (aux v t).1
    exact le v
  refine (countPalettes R Q ?_).trans (monoSum fun v _ => paid v)
  intro k v m
  by_cases f : k = z
  · subst k
    by_cases n : v ∈ N
    · obtain ⟨u,t,b⟩ := d v n
      exact ⟨u,by simp [Q,t],b⟩
    have get : ∃ u, closed J u v ∧ z ∈ P u := by
      by_contra! fail
      exact n (mem_filter.mpr ⟨m,fail⟩)
    obtain ⟨u,b,t⟩ := get
    exact ⟨u,by by_cases j : u ∈ I <;> simp [Q,j,t],b⟩
  by_cases a : v ∈ I
  · obtain ⟨u,b,t⟩ := (aux v a).2
    have n : u ∉ I := fun p => i v a u p b
    exact ⟨u,by simp [Q,n,t k f],.inr (J.symm b)⟩
  by_cases l : k ∈ P v
  · exact ⟨v,by simp [Q,a,l],self J v⟩
  obtain ⟨u,e,g⟩ := ordinary v m k f l
  exact ⟨u,by by_cases j : u ∈ I <;> simp [Q,j,g,sub u g],.inr (J.symm e)⟩

variable {X : Type} {F : Frame X} {U : Finset X} {c : X → C}

structure Rule (F : Frame X) (U : Finset X) (c : X → C) : Prop where
  supply : ∀ k, ∃ s ∈ F.2, ∀ y ∈ U, c y = k → y ∈ s
  center : ∃ z ∈ U, c z = 0 ∧ ∀ y ∈ U, (z ∈ F.1 y ↔ c y = 0)
  complete : ∀ i ∈ U, c i ≠ 0 → ∀ y ∈ U, c y = c i → y ∈ F.1 i
  incomplete : ∀ i ∈ U, c i = 0 → ∀ k, k ≠ 0 → ∃ y ∈ U, c y = k ∧ y ∉ F.1 i

variable (U F c) (D : Stock X (Finset X))
def Hit (v : D.H) (y : X) :=
  (∃ i ∈ D.A v, y ∈ F.1 i) ∨ (∃ s ∈ D.B v, s ∈ F.2 ∧ y ∈ s)
def good (v : D.H) :=
  univ.filter fun k => ∀ y ∈ U, c y = k → Hit F D v y
def base (v : D.H) := if (good F U c D v).card < w D v then
    insert 0 (good F U c D v) else good F U c D v
def occ (v : D.H) := ((D.A v).filter (fun i => i ∈ U ∧ c i ≠ 0)).image c
variable {U F c}
variable (h : Valid F) (p : Rule F U c) (rank : Rank F.2 3 (fun y => y ∈ U))

include h p rank in
theorem budget (v : D.H) : (base F U c D v).card ≤ w D v := by
  unfold base
  split
  next t => exact (card_insert_le ..).trans t
  choose s m e using p.supply
  let A := good F U c D v
  let B := univ \ A
  let L := (D.A v).image F.1 ∪ (D.B v).filter (· ∈ F.2)
  have g := rank (L ∪ B.image s) (by
    intro a t
    rcases mem_union.mp t with q|q
    · rcases mem_union.mp q with z|z
      · obtain ⟨i,_,rfl⟩ := mem_image.mp z;exact h.2.2.1 _
      exact (mem_filter.mp z).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp q
    exact m i) (by
      intro y a
      by_cases b : c y ∈ A
      · rcases (mem_filter.mp b).2 y a rfl with ⟨i,t,r⟩|⟨i,t,d,r⟩
        · exact ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ t)),r⟩
        exact ⟨_,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨t,d⟩)),r⟩
      exact ⟨_,mem_union_right _ (mem_image_of_mem s (show c y ∈ B from
        mem_sdiff.mpr ⟨mem_univ _,b⟩)),e _ y a rfl⟩)
  have l : L.card ≤ w D v :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
  have z := g.trans ((card_union_le ..).trans (Nat.add_le_add l card_image_le))
  have u : B.card + A.card = 3 := (card_sdiff_add_card_eq_card (subset_univ _)).trans
    (by simp [C])
  change A.card ≤ _
  omega

theorem inner (v : D.H) : good F U c D v ⊆ base F U c D v := by
  unfold base
  split
  · exact subset_insert ..
  exact Subset.refl _

include p in
theorem tight (v : D.H) (b : 0 ∉ base F U c D v)
    {i} (a : i ∈ D.A v) (m : i ∈ U) (e : c i = 0) :
    ∀ k, k ≠ 0 → k ∈ base F U c D v := by
  have d : w D v ≤ (good F U c D v).card :=
    Nat.le_of_not_lt fun l => b (by simp [base,l])
  have l := card_pos.mpr (show (D.A v).Nonempty from ⟨i,a⟩)
  have z : 0 ∉ good F U c D v := fun q => b (inner D v q)
  have two : 2 ≤ (good F U c D v).card := by
    by_contra! lt
    unfold w at d
    have no : D.B v = ∅ := card_eq_zero.mp (by omega)
    have ar := (eq_of_subset_of_card_le (singleton_subset_iff.mpr a)
      (by rw [card_singleton];omega)).symm
    obtain ⟨k,t⟩ := card_pos.mp (show 0 < (good F U c D v).card by omega)
    obtain ⟨y,u,g,f⟩ := p.incomplete i m e k (fun q => z (q ▸ t))
    have r := (mem_filter.mp t).2 y u g
    simp [Hit,ar,no,f] at r
  have eq : insert 0 (good F U c D v) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_insert_of_notMem z,card_univ];change 3 ≤ _;omega)
  intro k q
  apply inner D
  exact (mem_insert.mp (show k ∈ insert 0 (good F U c D v) by rw [eq];exact mem_univ _)).resolve_left q

include h p rank in
theorem applyRule : Target F U := by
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
  refine reassign W.J W.R 0 (base F U c W) (occ U c W) (w W) (budget W h p rank) ?_ ?_ ?_
  · intro v k a
    obtain ⟨i,t,rfl⟩ := mem_image.mp a
    obtain ⟨j,u,d⟩ := mem_filter.mp t
    exact inner W _ (mem_filter.mpr ⟨mem_univ _,fun y l b =>
      .inl ⟨i,j,p.complete _ u d _ l b⟩⟩)
  · intro v m k q b
    obtain ⟨u,e,i,j,t,rfl⟩ := absent v m k b
    exact ⟨u,e,mem_image_of_mem _ (mem_filter.mpr ⟨j,t,q⟩)⟩
  intro v m n
  obtain ⟨u,e,i,j,t,r⟩ := absent v m 0 (n v (self _ _))
  refine ⟨?_,u,e,tight W p u (n _ (.inr (W.J.symm e))) j t r⟩
  obtain ⟨z,l,f,g⟩ := p.center
  have hit : Hit F W v z := by
    refine (source v m z l).resolve_right ?_
    rintro ⟨a,b,d⟩
    apply n a (.inr (W.J.symm b))
    apply inner W
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact fun y h' q => .inl ⟨z,d,h.2.1 _ _ ((g y h').mpr q)⟩
  let E := (W.A v).filter (fun a => a ∈ U ∧ c a ≠ 0)
  have le : (occ U c W v).card ≤ E.card := card_image_le
  have sub : E ⊆ W.A v := filter_subset ..
  unfold w
  rcases hit with ⟨a,b,d⟩|⟨a,b,_⟩
  · have no : a ∉ E := by
      intro r'
      obtain ⟨_,s,q⟩ := mem_filter.mp r'
      exact q ((g _ s).mp d)
    have lt := card_lt_card (show E ⊂ W.A v from ⟨sub,fun z' => no (z' b)⟩)
    omega
  have a' := card_pos.mpr (show (W.B v).Nonempty from ⟨a,b⟩)
  have b' := card_le_card sub
  omega
end
end Relative.Focus
