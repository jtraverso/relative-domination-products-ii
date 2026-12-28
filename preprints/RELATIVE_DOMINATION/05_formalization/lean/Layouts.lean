import RankThreeTail
import Relative.PrivateRows

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
/-- A certificate for a physical packing. A trace meeting two of the
three rows could be completed by at most two further traces. -/
theorem tripleTest {X : Type} {F : Frame X} (h : Valid F)
    {Y : Finset X} (n : Y.card = 3)
    (cover : ∀ y ∈ Y, ∃ u v : X, ∀ x, x ∉ Y ∨ x = y → x ∈ F.1 u ∪ F.1 v) :
    Physical.Pack F.2 Y := by
  intro s m
  by_contra! l
  rw [inter_comm] at l
  have t := card_sdiff_add_card_inter Y s
  have small : (Y \ s).card ≤ 1 := by omega
  have p : ∃ y ∈ Y, ∀ z ∈ Y, z ∉ s → z = y := by
    by_cases z : (Y \ s).card = 0
    · obtain ⟨y,a⟩ := card_pos.mp (show 0 < Y.card by omega)
      refine ⟨y,a,fun i b c => ?_⟩
      have f : i ∈ Y \ s := mem_sdiff.mpr ⟨b,c⟩
      rw [card_eq_zero.mp z] at f
      simp at f
    obtain ⟨y,e⟩ := card_eq_one.mp (show (Y \ s).card = 1 by omega)
    have a : y ∈ Y \ s := by simp [e]
    refine ⟨y,(mem_sdiff.mp a).1,fun i b c => ?_⟩
    have f : i ∈ Y \ s := mem_sdiff.mpr ⟨b,c⟩
    rwa [e,mem_singleton] at f
  obtain ⟨y,a,d⟩ := p
  obtain ⟨u,v,g⟩ := cover y a
  have r := h.2.2.2 {s,F.1 u,F.1 v} (insert_subset m (insert_subset (h.2.2.1 _)
    (singleton_subset_iff.mpr (h.2.2.1 _)))) (by
      intro i _
      by_cases b : i ∈ s
      · exact ⟨_,mem_insert_self ..,b⟩
      rcases mem_union.mp (g i (or_iff_not_imp_left.mpr fun j => d i (of_not_not j) b)) with q|q
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),q⟩
      exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),q⟩)
  exact absurd (r.trans card_le_three) (by decide)

theorem obstruction {X : Type} [Fintype X] {F : Frame X} (h : Valid F) (sp : Sparse F)
    (none : isolated F = ∅) {D f} (m : Layout F D f)
    (n : D.card = 4) {z} (one : freeRows F D f = {z})
    {i} (a : i ∈ D) (b : z ∈ F.1 i) :
    ∃ j ∈ D, j ≠ i ∧ ∃ k ∈ D, k ∉ F.1 i ∧ k ∉ F.1 j := by
  by_contra! bad
  let Y := (D.erase i).image f
  have inj : Set.InjOn f ↑(D.erase i) := by
    intro x u y v e
    have d := m.2.2.2 _ (mem_of_mem_erase u)
    have p := m.2.2.2 _ (mem_of_mem_erase v)
    exact (d.2.2.2 y (mem_of_mem_erase v) (by rw [e];exact p.2.2.1)).symm
  have size : Y.card = 3 := by
    unfold Y;rw [card_image_of_injOn inj,card_erase_of_mem a,n]
  apply sp Y size
  apply tripleTest h size
  intro y t
  obtain ⟨j,u,rfl⟩ := mem_image.mp t
  obtain ⟨ne,g⟩ := mem_erase.mp u
  refine ⟨i,j,?_⟩
  intro k q
  rcases q with r|rfl
  · by_cases l : k ∈ D
    · exact mem_union.mpr (or_iff_not_imp_left.mpr (bad j g ne k l))
    by_cases p : k ∈ D.image f
    · obtain ⟨w,v,rfl⟩ := mem_image.mp p
      have e : w = i := by
        by_contra f'
        exact r (mem_image_of_mem _ (mem_erase.mpr ⟨f',v⟩))
      subst w
      exact mem_union_left _ (m.2.2.2 i a).2.2.1
    have e : k ∈ freeRows F D f := by simp [freeRows,active,none,l,p]
    rw [one,mem_singleton] at e
    exact mem_union_left _ (e.symm ▸ b)
  exact mem_union_right _ (m.2.2.2 _ g).2.2.1


def forced {X : Type} [Fintype X] (F : Frame X) (x : X) (D : Finset X) (f : X → X) :=
  (linked F D).filter fun i => f i ∈ K F x

theorem secondRow {X : Type} [Fintype X] {F : Frame X} (h : Saturated F)
    {x : X} (a : isolated F = {x}) {D f} (m : Layout F D f) (n : D.card = 3)
    {i} (b : i ∈ forced F x D f) :
    ∃ y ∈ freeRows F D f, y ∈ F.1 i ∧ ∀ j ∈ D, y ∈ F.1 j → j = i := by
  obtain ⟨l,q⟩ := mem_filter.mp b
  obtain ⟨t,k,u,e,g⟩ := mem_filter.mp l
  have r := (critical h (mem_filter.mp q).2.1).mp q
  have sub : (D.erase i).image F.1 ⊆ F.2 := by
    intro z v
    obtain ⟨j,_,rfl⟩ := mem_image.mp v
    exact h.1.2.2.1 _
  by_contra! fail
  have c := r _ sub (by
    rintro y ⟨ne,d⟩
    have act : y ∈ active F := by simp [active,a,ne]
    have alt : ∃ j ∈ D.erase i, y ∈ F.1 j := by
      by_cases w : y ∈ D
      · by_cases p : y = i
        · subst y;exact ⟨k,mem_erase.mpr ⟨e.symm,u⟩,g⟩
        exact ⟨y,mem_erase.mpr ⟨p,w⟩,h.1.1 _⟩
      by_cases z : y ∈ D.image f
      · obtain ⟨j,l,rfl⟩ := mem_image.mp z
        exact ⟨j,mem_erase.mpr ⟨fun eq => d (congrArg f eq),l⟩,(m.2.2.2 j l).2.2.1⟩
      obtain ⟨j,l,p⟩ := m.2.1 y act
      by_cases eq : j = i
      · subst j
        obtain ⟨j,v,r',s⟩ := fail y (mem_sdiff.mpr ⟨act,by simp [w,z]⟩) p
        exact ⟨j,mem_erase.mpr ⟨s,v⟩,r'⟩
      exact ⟨j,mem_erase.mpr ⟨eq,l⟩,p⟩
    obtain ⟨j,l,p⟩ := alt
    exact ⟨_,mem_image_of_mem _ l,p⟩)
  have sz := c.trans card_image_le
  rw [card_erase_of_mem t,n] at sz
  contradiction

theorem forcedBound {X : Type} [Fintype X] {F : Frame X} (h : Saturated F)
    {x : X} (a : isolated F = {x}) {D f} (m : Layout F D f) (n : D.card = 3) :
    (forced F x D f).card ≤ (freeRows F D f).card := by
  let E := forced F x D f
  have pick (i : X) : ∃ y, i ∈ E →
      y ∈ freeRows F D f ∧ y ∈ F.1 i ∧ ∀ j ∈ D, y ∈ F.1 j → j = i := by
    by_cases t : i ∈ E
    · obtain ⟨y,p⟩ := secondRow h a m n t
      exact ⟨y,fun _ => p⟩
    exact ⟨i,fun b => (t b).elim⟩
  choose g spec using pick
  have inj : Set.InjOn g ↑E := by
    intro i u j v eq
    have p : i ∈ D := (mem_filter.mp (mem_filter.mp (show i ∈ forced F x D f from u)).1).1
    exact (spec j v).2.2 i p (by rw [← eq];exact (spec i u).2.1)
  have sub : E.image g ⊆ freeRows F D f := by
    intro y t
    obtain ⟨i,u,rfl⟩ := mem_image.mp t
    exact (spec i u).1
  simpa only [card_image_of_injOn inj] using card_le_card sub

theorem noTail {X : Type} [Fintype X] {F : Frame X} (h : Saturated F) (size : Fintype.card X = 9)
    {x : X} (a : isolated F = {x}) {D f} (m : Layout F D f) (n : D.card = 3)
    (e : T F x = ∅) : ∃ i ∈ D, ∀ j ∈ D, i ∈ F.1 j → i = j := by
  by_contra! r
  have s : D ⊆ forced F x D f := by
    intro i t
    obtain ⟨j,b,g,d⟩ := r i t
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨t,j,b,d,g⟩,?_⟩
    by_contra p
    have u := (m.2.2.2 i t).1
    have q : f i ≠ x := by simpa [active,a] using u
    have v : f i ∈ T F x := mem_filter.mpr ⟨mem_univ _,q,p⟩
    simp [e] at v
  have l := (card_le_card s).trans (forcedBound h a m n)
  have z := (layoutSize h.1 m).2
  rw [a,card_singleton] at z
  rw [size] at z
  omega

/-- When every active row is critical, every dominating triple
has an isolated center in its induced graph. -/
theorem everyTriple {X : Type} [Fintype X] {F : Frame X} (h : Saturated F)
    (size : Fintype.card X = 9) {x : X} (a : isolated F = {x})
    (e : T F x = ∅) {D : Finset X} (s : D ⊆ active F)
    (c : RealCover F (active F) D) (n : D.card = 3) :
    ∃ i ∈ D, ∀ j ∈ D, i ∈ F.1 j → i = j := by
  by_contra! r
  have mn (E) (_ : E ⊆ active F) (l : RealCover F (active F) E) : D.card ≤ E.card := by
    have z := realLower h.1 l
    rw [a,card_singleton] at z
    omega
  have priv (i : X) : ∃ y, i ∈ D → y ∈ active F ∧ y ∉ D ∧ y ∈ F.1 i ∧
      ∀ j ∈ D, y ∈ F.1 j → j = i := by
    by_cases t : i ∈ D
    swap
    · exact ⟨i,fun l => (t l).elim⟩
    obtain ⟨k,b,v,d⟩ := r i t
    by_contra! no
    have q := mn (D.erase i) ((erase_subset ..).trans s) (by
      intro y u
      by_cases l : y ∈ D
      · by_cases g : y = i
        · subst y;exact ⟨k,mem_erase.mpr ⟨d.symm,b⟩,v⟩
        exact ⟨y,mem_erase.mpr ⟨g,l⟩,h.1.1 y⟩
      obtain ⟨j,w,p⟩ := c y u
      by_cases g : j = i
      · subst j
        obtain ⟨j,w',p',g'⟩ := (no y).2 u l p
        exact ⟨j,mem_erase.mpr ⟨g',w'⟩,p'⟩
      exact ⟨j,mem_erase.mpr ⟨g,w⟩,p⟩)
    exact (not_lt_of_ge q) (card_erase_lt_of_mem t)
  choose f spec using priv
  have m : Layout F D f := ⟨s,c,mn,spec⟩
  obtain ⟨i,t,g⟩ := noTail h size a m n e
  obtain ⟨j,b,u,d⟩ := r i t
  exact d (g j b u)

/-- Sizes in a minimum real cover equipped with external private witnesses.
The number of free rows excludes all isolated rows. -/
def Shapes (F : Frame X9) (D : Finset X9) (f : X9 → X9) :=
  (isolated F = ∅ ∧ D.card = 4 ∧ ∃ z, freeRows F D f = {z} ∧
    ∀ i ∈ D, z ∈ F.1 i → z ∉ F.1 (f i) ∧
      ∃ j ∈ D, j ≠ i ∧ ∃ k ∈ D, k ∉ F.1 i ∧ k ∉ F.1 j) ∨
  ((isolated F).card = 1 ∧
    ((D.card = 3 ∧ (freeRows F D f).card = 2 ∧
      ∀ x, isolated F = {x} → (forced F x D f).card ≤ 2 ∧
        (T F x = ∅ → ∃ i ∈ D, ∀ j ∈ D, i ∈ F.1 j → i = j)) ∨
     (D.card = 4 ∧ freeRows F D f = ∅))) ∨
  ((isolated F).card = 2 ∧
    ((D.card = 2 ∧ (freeRows F D f).card = 3) ∨
     (D.card = 3 ∧ (freeRows F D f).card = 1)))

theorem shapes {F : Frame X9} (h : Saturated F) (sp : Sparse F) (a : (isolated F).card ≤ 2)
    {D f} (m : Layout F D f) : Shapes F D f ∨ (sys F h.1).Bound 4 := by
  obtain ⟨l,s⟩ := layoutSize h.1 m
  change _ = 9 at s
  by_cases z : (isolated F).card = 0
  · have q : D.card = 4 := by omega
    obtain ⟨x,t⟩ := card_eq_one.mp (show (freeRows F D f).card = 1 by omega)
    have e := card_eq_zero.mp z
    by_cases no : ∀ i ∈ D, x ∈ F.1 i → x ∉ F.1 (f i)
    · exact .inl (.inl ⟨e,q,x,t,fun i u v => ⟨no i u v, by
        obtain ⟨j,g,d,k,r,w⟩ := obstruction h.1 sp e m q t u v
        exact ⟨j,g,d,k,r,w⟩⟩⟩)
    push Not at no
    obtain ⟨i,u,v,b⟩ := no
    exact .inr (triangle h.1 e m q t u v b)
  left;right
  by_cases r : (isolated F).card = 1
  · left
    refine ⟨r,?_⟩
    by_cases l3 : D.card = 3
    · left
      have sz : (freeRows F D f).card = 2 := by omega
      refine ⟨l3,sz,fun y t => ⟨(forcedBound h t m l3).trans sz.le,noTail h rfl t m l3⟩⟩
    right;rw [← card_eq_zero];omega
  right;omega

theorem layoutGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → Unpaid F →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [pending]
  constructor
  · exact fun p F h a b _ _ _ _ => p F h a b
  intro p F h a b
  have n : (isolated F).card ≤ 2 := by
    rcases b with l|⟨l,_⟩|⟨_,⟨l,_⟩,_⟩ <;> simp [l]
  obtain ⟨D,f,m⟩ := layout h.1
  exact (shapes h a.1 n m).elim (p F h a b D f m) id
end
end Relative.Saturation
