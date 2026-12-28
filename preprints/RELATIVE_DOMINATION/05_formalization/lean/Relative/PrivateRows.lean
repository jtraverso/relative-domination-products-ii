import Relative.Residual

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {U : Finset X}

def RealCover (F : Frame X) (U D : Finset X) :=
  ∀ y ∈ U, ∃ x ∈ D, y ∈ F.1 x

def linked (F : Frame X) (D : Finset X) :=
  D.filter fun x => ∃ y ∈ D, x ≠ y ∧ x ∈ F.1 y

/-- Every center has a private row outside the chosen minimum cover. -/
def Private (F : Frame X) (U D : Finset X) (f : X → X) :=
  ∀ x ∈ D, f x ∈ U ∧ f x ∉ D ∧ f x ∈ F.1 x ∧ ∀ z ∈ D, f x ∈ F.1 z → z = x

theorem privateRows (h : Valid F)
    (neighbor : ∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ y ∈ F.1 x) :
    ∃ D ⊆ U, RealCover F U D ∧ (∀ E ⊆ U, RealCover F U E → D.card ≤ E.card) ∧
      ∃ f, Private F U D f := by
  let W := U.powerset.filter (RealCover F U)
  have ok (D) : D ∈ W ↔ D ⊆ U ∧ RealCover F U D := by simp [W]
  obtain ⟨A,m,t⟩ := exists_min_image W card
    ⟨U,(ok U).mpr ⟨Subset.refl _,fun x a => ⟨x,a,h.1 x⟩⟩⟩
  obtain ⟨D,d,best⟩ := exists_max_image (W.filter fun D => D.card ≤ A.card)
    (fun E => (linked F E).card) ⟨A,mem_filter.mpr ⟨m,le_rfl⟩⟩
  obtain ⟨w,l⟩ := mem_filter.mp d
  obtain ⟨s,c⟩ := (ok D).mp w
  have mn : ∀ E ⊆ U, RealCover F U E → D.card ≤ E.card :=
    fun E u v => l.trans (t E ((ok E).mpr ⟨u,v⟩))
  refine ⟨D,s,c,mn,?_⟩
  unfold Private
  apply (Classical.skolem (p := fun x y : X => x ∈ D → y ∈ U ∧ y ∉ D ∧ y ∈ F.1 x ∧ ∀ z ∈ D, y ∈ F.1 z → z = x)).mp
  intro x
  by_cases a : x ∈ D
  swap
  · exact ⟨x,fun z => (a z).elim⟩
  by_contra! no
  have alt (y) (b : y ∈ U) (n : y ∉ D) :
      ∃ z ∈ D.erase x, y ∈ F.1 z := by
    obtain ⟨i,j,k⟩ := c y b
    by_cases e : i = x
    · subst i
      obtain ⟨z,u,v,r⟩ := (no y).2 b n k
      exact ⟨z,mem_erase.mpr ⟨r,u⟩,v⟩
    exact ⟨i,mem_erase.mpr ⟨e,j⟩,k⟩
  have rem (y) (b : y ∈ U) (n : y ≠ x) : ∃ z ∈ D.erase x, y ∈ F.1 z := by
    by_cases k : y ∈ D
    · exact ⟨y,mem_erase.mpr ⟨n,k⟩,h.1 y⟩
    exact alt y b k
  have alone (i) (p : i ∈ D) (e : x ∈ F.1 i) : i = x := by
    by_contra q
    have z := mn _ ((erase_subset x D).trans s) (by
      intro y b
      by_cases k : y = x
      · subst y;exact ⟨i,mem_erase.mpr ⟨q,p⟩,e⟩
      exact rem y b k)
    exact (not_lt_of_ge z) (card_erase_lt_of_mem a)
  obtain ⟨y,b,j,k⟩ := neighbor x (s a)
  have n : y ∉ D := fun u => j (alone _ u (h.2.1 _ _ k))
  let E := insert y (D.erase x)
  have add : D.erase x ⊆ E := subset_insert ..
  have e : RealCover F U E := by
    intro z u
    by_cases r : z = x
    · subst z;exact ⟨y,mem_insert_self ..,h.2.1 _ _ k⟩
    obtain ⟨i,g,f⟩ := rem z u r
    exact ⟨i,add g,f⟩
  have sz : E.card ≤ A.card := (card_insert_le ..).trans
    (by rw [card_erase_add_one a];exact l)
  have le := best E (mem_filter.mpr ⟨(ok E).mpr
    ⟨insert_subset b ((erase_subset ..).trans s),e⟩,sz⟩)
  have sub : linked F D ⊆ linked F E := by
    intro i u
    obtain ⟨q,z,g,v,f⟩ := mem_filter.mp u
    have ni : i ≠ x := by
      rintro rfl
      exact v (alone _ g f).symm
    have nz : z ≠ x := by
      rintro rfl
      exact v (alone _ q (h.2.1 _ _ f))
    exact mem_filter.mpr ⟨add (mem_erase.mpr ⟨ni,q⟩),z,add (mem_erase.mpr ⟨nz,g⟩),v,f⟩
  obtain ⟨i,g,f⟩ := alt y b n
  have new : y ∈ linked F E := mem_filter.mpr
    ⟨mem_insert_self ..,i,add g,fun r => n (r.symm ▸ mem_of_mem_erase g),f⟩
  exact n (mem_filter.mp (show y ∈ linked F D by rw [eq_of_subset_of_card_le sub le];exact new)).1

theorem countPrivate {D : Finset X} {f} (s : D ⊆ U) (p : Private F U D f) :
    (U \ (D ∪ D.image f)).card + 2 * D.card = U.card := by
  have inj : Set.InjOn f ↑D := by
    intro x a y b e
    exact ((p x a).2.2.2 y b (by rw [e];exact (p y b).2.2.1)).symm
  have dj : Disjoint D (D.image f) := by
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨i,t,rfl⟩ := mem_image.mp b
    exact (p i t).2.1 a
  have sub : D ∪ D.image f ⊆ U := union_subset s (by
    intro z b
    obtain ⟨i,t,rfl⟩ := mem_image.mp b
    exact (p i t).1)
  have e := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dj,card_image_of_injOn inj] at e
  omega

variable [Fintype X]
def active (F : Frame X) := univ \ isolated F

theorem activeNeighbor (h : Valid F) (x) (a : x ∈ active F) :
    ∃ y ∈ active F, y ≠ x ∧ y ∈ F.1 x := by
  have u : ∃ y ∈ F.1 x, y ≠ x := by
    by_contra! fail
    have e : F.1 x = {x} := Subset.antisymm
      (fun y m => mem_singleton.mpr (fail y m)) (singleton_subset_iff.mpr (h.1 x))
    exact (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  obtain ⟨y,j,k⟩ := u
  refine ⟨y,mem_sdiff.mpr ⟨mem_univ _,?_⟩,k,j⟩
  intro b
  have v := h.2.1 _ _ j
  rw [iso y b] at v
  exact k (mem_singleton.mp v).symm

theorem realLower (h : Valid F) {D : Finset X} (r : RealCover F (active F) D) :
    4 ≤ D.card + (isolated F).card := by
  have sub : (D ∪ isolated F).image F.1 ⊆ F.2 := by
    intro z m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact h.2.2.1 x
  apply le_trans (h.2.2.2 _ sub _)
  · exact card_image_le.trans (card_union_le ..)
  intro x _
  by_cases a : x ∈ isolated F
  · exact ⟨_,mem_image_of_mem F.1 (mem_union_right D a),h.1 _⟩
  obtain ⟨i,t,p⟩ := r x (mem_sdiff.mpr ⟨mem_univ _,a⟩)
  exact ⟨_,mem_image_of_mem F.1 (mem_union_left _ t),p⟩

def Layout (F : Frame X) (D : Finset X) (f : X → X) :=
  D ⊆ active F ∧ RealCover F (active F) D ∧
    (∀ E ⊆ active F, RealCover F (active F) E → D.card ≤ E.card) ∧
    Private F (active F) D f

theorem layout (h : Valid F) : ∃ D f, Layout F D f := by
  obtain ⟨D,s,r,m,f,p⟩ := privateRows h (activeNeighbor h)
  exact ⟨D,f,s,r,m,p⟩

def freeRows (F : Frame X) (D : Finset X) (f : X → X) :=
  active F \ (D ∪ D.image f)

theorem layoutSize (h : Valid F) {D f} (m : Layout F D f) :
    4 ≤ D.card + (isolated F).card ∧
    (freeRows F D f).card + 2 * D.card + (isolated F).card = Fintype.card X := by
  refine ⟨realLower h m.2.1,?_⟩
  unfold freeRows
  rw [countPrivate m.1 m.2.2.2]
  exact (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ

/- Four overlapping cliques suffice. Real rows outside their own assigned
color need no restriction. -/
omit [Fintype X] in
theorem cliqueCover (h : Valid F) {D : Finset X} (n : D.card = 4) (B : X → Finset X)
    (center : ∀ i ∈ D, i ∈ B i) (all : ∀ x, ∃ i ∈ D, x ∈ B i)
    (complete : ∀ i ∈ D, ∀ x ∈ B i, B i ⊆ F.1 x) : (sys F h).Bound 4 := by
  have assign (x : X) : ∃ i : D, x ∈ B i ∧ (x ∈ D → i.val = x) := by
    by_cases a : x ∈ D
    · exact ⟨⟨x,a⟩,center x a,fun _ => rfl⟩
    obtain ⟨i,b,d⟩ := all x
    exact ⟨⟨i,b⟩,d,fun z => (a z).elim⟩
  choose c hit fix using assign
  have full (x : X) : Absorb.Full c (c x) (F.1 x) := by
    intro y u
    exact complete _ (c x).property _ (hit x) (u ▸ hit y)
  let p : Shared.Kit F c := {
    dest := id
    idem := fun _ => rfl
    patch := F.1
    mem := h.2.2.1
    ext := fun _ => Subset.refl _
    supply := fun i => F.1 i.val
    inside := fun _ => h.2.2.1 _
    fills := fun i y q => complete _ i.property _ (center _ i.property) (q ▸ hit y)
    rep := fun i _ => ⟨i.val,Subtype.ext (fix _ i.property)⟩
    spill := fun x t => (t (full x)).elim
    guard := fun _ x _ t => (t (full x)).elim }
  have size : Fintype.card D = 4 := (Fintype.card_coe _).trans n
  have q := Shared.shared p (by rw [size];exact h.2.2.2) h.1
  rw [size] at q
  exact q

theorem triangle (h : Valid F) (none : isolated F = ∅) {D f} (m : Layout F D f)
    (n : D.card = 4) {z} (one : freeRows F D f = {z})
    {i} (a : i ∈ D) (b : z ∈ F.1 i) (c : z ∈ F.1 (f i)) :
    (sys F h).Bound 4 := by
  let B := fun j => if i = j then insert z ({j,f j} : Finset X) else {j,f j}
  have sub (j) : ({j,f j} : Finset X) ⊆ B j := by
    unfold B;split
    · exact subset_insert ..
    exact Subset.refl _
  refine cliqueCover h n B (fun j _ => sub j (mem_insert_self ..)) ?_ ?_
  · intro y
    by_cases u : y ∈ D
    · exact ⟨y,u,sub y (mem_insert_self ..)⟩
    by_cases v : y ∈ D.image f
    · obtain ⟨j,t,rfl⟩ := mem_image.mp v
      exact ⟨j,t,sub j (mem_insert_of_mem (mem_singleton_self _))⟩
    have e : y ∈ freeRows F D f := by simp [freeRows,active,none,u,v]
    rw [one,mem_singleton] at e
    exact ⟨i,a,by simp [B,e]⟩
  intro j t x u
  have d := (m.2.2.2 _ t).2.2.1
  unfold B at u ⊢
  split_ifs at u ⊢ with e
  · subst j
    simp only [mem_insert, mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact insert_subset (h.1 _) (insert_subset (h.2.1 _ _ b)
        (singleton_subset_iff.mpr (h.2.1 _ _ c)))
    · exact insert_subset b (insert_subset (h.1 _) (singleton_subset_iff.mpr d))
    exact insert_subset c (insert_subset (h.2.1 _ _ d) (singleton_subset_iff.mpr (h.1 _)))
  simp only [mem_insert,mem_singleton] at u
  rcases u with rfl|rfl
  · exact insert_subset (h.1 _) (singleton_subset_iff.mpr d)
  exact insert_subset (h.2.1 _ _ d) (singleton_subset_iff.mpr (h.1 _))
end
end Relative.Saturation
