import Relative.FullLoss
import Relative.Pairing

namespace Relative.Three
open Finset Saturation Absorb
open scoped Classical
noncomputable section
abbrev C := Fin 3
variable {X : Type} {F : Frame X} {U : Finset X} {c : X → C}

/-- A test on the real graph with one supply trace for each block. -/
structure Pattern (F : Frame X) (U : Finset X) (c : X → C) : Prop where
  supply : ∀ k, ∃ s ∈ F.2, ∀ y ∈ U, c y = k → y ∈ s
  one : ∀ i ∈ U, ∀ k, c i ≠ k → ∃ y ∈ U, c y = k ∧ y ∉ F.1 i
  two : ∀ i ∈ U, ∀ j ∈ U, c i ≠ c j →
    ∃ y ∈ U, c y ≠ c i ∧ c y ≠ c j ∧ y ∉ F.1 i ∧ y ∉ F.1 j
  anchor : ∀ k, ∃ i ∈ U, c i = k ∧
    ((∀ y ∈ U, c y = k → y ∈ F.1 i) ∨ (∀ y ∈ U, y ∈ F.1 i → c y = k))

variable (F U c) (D : Stock X (Finset X))
def O (v : D.H) := (D.A v ∩ U).image c
def tab : Table D.H X C where
  valid _ := True
  compat _ _ := True
  row v i := i ∈ D.A v ∩ U
  hor v i := i ∉ U ∨ (∃ j ∈ D.A v, i ∈ F.1 j) ∨ ∃ a ∈ D.B v, a ∈ F.2 ∧ i ∈ a
  col := c
  w := w D
  O := O U c D
  spare _ := card_image_le.trans ((card_le_card inter_subset_left).trans (Nat.le_add_right ..))
  present _ _ t := mem_image_of_mem c t
  pick v _ := FullLoss.select (O U c D v)
  fill v t := FullLoss.fill (O U c D v) t (w D v)

variable {F U c}
variable (h : Valid F) (p : Pattern F U c) (rank : Rank F.2 3 (fun x => x ∈ U))

theorem covered (v : D.H) {y : X} (m : c y ∈ (tab F U c D).free v) :
    (tab F U c D).hor v y := by
  by_contra f
  exact (mem_sdiff.mp m).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y,rfl,f⟩))

include h p rank
theorem freeCost (v : D.H) : ((tab F U c D).free v).card ≤ w D v := by
  choose s m e using p.supply
  let A := (tab F U c D).free v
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
      · rcases covered D v b with u|⟨i,t,r⟩|⟨i,t,d,r⟩
        · exact (u a).elim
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

theorem excess (v : D.H) (d : (tab F U c D).exceptional v) :
    w D v = 2 ∧ ∃ i ∈ D.A v ∩ U, O U c D v = {c i} ∧
      (tab F U c D).free v = univ.erase (c i) := by
  let P := O U c D v
  let B := (tab F U c D).free v
  have dis : Disjoint P B := disjoint_left.mpr fun _ t a =>
    (mem_sdiff.mp a).2 (mem_union_left _ t)
  have z : P.card + B.card ≤ 3 := by
    rw [← card_union_of_disjoint dis];exact (card_le_univ _).trans (by simp [C])
  change w D v < P.card + B.card at d
  have l : B.card ≤ w D v := freeCost D h p rank v
  have a := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨k,t⟩ := a
  obtain ⟨i,m,rfl⟩ := mem_image.mp t
  have ia := (mem_inter.mp m).1
  have iu := (mem_inter.mp m).2
  have wp := card_pos.mpr (show (D.A v).Nonempty from ⟨i,ia⟩)
  have lower : 2 ≤ w D v := by
    by_contra! low
    unfold w at low
    have b : D.B v = ∅ := card_eq_zero.mp (by omega)
    have a' : D.A v = {i} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr ia) (by rw [card_singleton];omega) |>.symm
    have po : P.card ≤ 1 := card_image_le.trans ((card_le_card inter_subset_left).trans (by omega))
    unfold w at d
    obtain ⟨j,e⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨y,u,g,s⟩ := p.one i iu j (fun q => disjoint_left.mp dis (q ▸ t) e)
    have r := covered D v (show c y ∈ B from g.symm ▸ e)
    simp [tab,a',b,u,s] at r
  have wt : w D v = 2 := by omega
  have full : P ∪ B = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_union_of_disjoint dis,card_univ];change 3 ≤ _;omega)
  have only : P = {c i} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr t)
    intro j a'
    obtain ⟨u,b,rfl⟩ := mem_image.mp a'
    by_contra f
    have ne : c i ≠ c u := fun g => f (mem_singleton.mpr g.symm)
    obtain ⟨y,r,k,q,o,s⟩ := p.two i iu u (mem_inter.mp b).2 ne
    have ij : i ≠ u := fun g => ne (congrArg c g)
    have sub := insert_subset ia (singleton_subset_iff.mpr (mem_inter.mp b).1)
    have two : ({i,u} : Finset X).card = 2 := by simp [ij]
    have ge := card_le_card sub
    unfold w at wt
    have no : D.B v = ∅ := card_eq_zero.mp (by omega)
    have ar := (eq_of_subset_of_card_le sub (by omega)).symm
    have j' : c y ∈ P ∪ B := by rw [full];exact mem_univ _
    have g : c y ∉ P := by simp [P,O,ar,iu,(mem_inter.mp b).2,k,q,inter_comm]
    have f' := covered D v ((mem_union.mp j').resolve_left g)
    simp [tab,no,ar,r,o,s] at f'
  refine ⟨wt,i,m,only,?_⟩
  change B = _
  ext j
  have q := show j ∈ P ∪ B by rw [full];exact mem_univ _
  rw [mem_erase]
  exact ⟨fun b => ⟨fun e => disjoint_left.mp dis (e.symm ▸ t) b,mem_univ _⟩,
    fun e => (mem_union.mp q).resolve_left (fun a' => e.1 (mem_singleton.mp (only ▸ a')))⟩

omit p h in
theorem hole (v : D.H) (z : w D v = 2) (f : X → Finset X) (ok : ∀ i, f i ∈ F.2) :
    ∃ y ∈ U, (∀ i ∈ D.A v, y ∉ f i) ∧ ∀ a ∈ D.B v, a ∈ F.2 → y ∉ a := by
  by_contra! n
  let L := (D.A v).image f ∪ (D.B v).filter (· ∈ F.2)
  have k := rank L (by
    intro a t
    rcases mem_union.mp t with q|q
    · obtain ⟨i,_,rfl⟩ := mem_image.mp q;exact ok i
    exact (mem_filter.mp q).2) (by
      intro y m
      by_cases e : ∃ i ∈ D.A v, y ∈ f i
      · obtain ⟨i,a,b⟩ := e
        exact ⟨_,mem_union_left _ (mem_image_of_mem _ a),b⟩
      obtain ⟨s,d,g,b⟩ := n y m (fun i t a => e ⟨i,t,a⟩)
      exact ⟨_,mem_union_right _ (mem_filter.mpr ⟨d,g⟩),b⟩)
  have l : L.card ≤ w D v :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
  omega

theorem works : (tab F U c D).Pass := by
  apply FullLoss.pass _ (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro v _ d
    obtain ⟨z,i,a,b,g⟩ := excess D h p rank v d
    obtain ⟨y,m,n,t⟩ := hole D rank v z F.1 h.2.2.1
    have e : ¬ (tab F U c D).hor v y := by
      rintro (l|⟨j,u,q⟩|⟨s,u,k,q⟩)
      · exact l m
      · exact n j u q
      exact t s u k q
    have r : c y = c i := by
      by_contra f
      exact e (covered D v (F := F) (U := U) (c := c) (y := y)
        (by rw [g];exact mem_erase.mpr ⟨f,mem_univ _⟩))
    exact ⟨by change 3 ≤ w D v + 1;omega,c i,b,mem_filter.mpr ⟨mem_univ _,y,r,e⟩,g⟩
  intro k
  obtain ⟨y,m,e,t⟩ := p.anchor k
  refine ⟨y,e,?_,?_⟩
  · intro v w0
    change (D.A v).card + (D.B v).card = 0 at w0
    have q : D.A v = ∅ := card_eq_zero.mp (by omega)
    have r : D.B v = ∅ := card_eq_zero.mp (by omega)
    simp [tab,q,r,m]
  intro v _ d a
  obtain ⟨z,i,_,b,g⟩ := excess D h p rank v d
  have eq := mem_singleton.mp (show c y ∈ ({c i} : Finset C) from
    b ▸ (show c y ∈ O U c D v from mem_image_of_mem _ a))
  obtain ⟨s,ms,r⟩ := p.supply k
  by_cases complete : ∀ u ∈ U, c u = k → u ∈ F.1 y
  · obtain ⟨u,a',l,o⟩ := hole D rank v z F.1 h.2.2.1
    have ne : c u ≠ k := fun q => l y (mem_inter.mp a).1 (complete _ a' q)
    have fr : c u ∈ (tab F U c D).free v := by
      rw [g,← eq,e];exact mem_erase.mpr ⟨ne,mem_univ _⟩
    rcases covered D v fr with no|⟨j,w',x'⟩|⟨j,w',q,x'⟩
    · exact no a'
    · exact l _ w' x'
    exact o _ w' q x'
  have inner := t.resolve_left complete
  let f' (j : X) := if j = y then s else F.1 j
  obtain ⟨u,a',l,o⟩ := hole D rank v z f' (by
    intro j;unfold f';split;exact ms;exact h.2.2.1 _)
  have ne : c u ≠ k := fun q => l y (mem_inter.mp a).1 (by simp [f',r u a' q])
  have fr : c u ∈ (tab F U c D).free v := by
    rw [g,← eq,e];exact mem_erase.mpr ⟨ne,mem_univ _⟩
  rcases covered D v fr with no|⟨j,w',x'⟩|⟨j,w',q,x'⟩
  · exact no a'
  · by_cases b' : j = y
    · subst j;exact ne (inner _ a' x')
    exact l _ w' (by simp [f',b',x'])
  exact o _ w' q x'

theorem bound (cov : ∀ v ∈ D.R, ∀ y ∈ U, (∃ i ∈ D.A v, y ∈ F.1 i) ∨
    (∃ s ∈ D.B v, s ∈ F.2 ∧ y ∈ s) ∨ ∃ u, D.J.Adj v u ∧ y ∈ D.A u) :
    3 * gamma (closed D.J) D.R ≤ D.cost := by
  letI := D.fin
  have r := (tab F U c D).applyTable (works D h p rank) D.J D.R id
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (by
      intro v m y z
      have t : y ∈ U := of_not_not fun n => z (.inl n)
      rcases cov v m y t with b|b|⟨u,e,a⟩
      · exact (z (.inr (.inl b))).elim
      · exact (z (.inr (.inr b))).elim
      exact ⟨u,e,mem_inter.mpr ⟨a,t⟩⟩)
  change _ ≤ ∑ v, ((D.A v).card + (D.B v).card) at r
  rw [sum_add_distrib] at r
  exact r
end
end Relative.Three
