import Relative.Isolates

namespace Relative.Saturation
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

def Claim (n : ℕ) :=
  ∀ (V H : Type) [Fintype V] [Fintype H] (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H), U.card = n → gamma (closed G) U = 4 →
    4 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R)

def Test (X : Type) [Fintype X] :=
  ∀ F : Frame X, ∀ h : Saturated F, (isolated F).card ≤ 2 → (sys F h.1).Bound 4

theorem sufficient (ok : Test X) : Claim (Fintype.card X) := by
  intro V H _ _ G J U R size rank
  let e : X ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_coe,size])
  let tr (v : V) := univ.filter (fun x : X => closed G v (e x).val)
  let F : Frame X := (fun x => tr (e x).val, univ.image tr)
  have valid : Valid F := by
    refine ⟨fun x => mem_filter.mpr ⟨mem_univ _,self _ _⟩,
      fun x y h => mem_filter.mpr ⟨mem_univ _,sym G _ _ (mem_filter.mp h).2⟩,
      fun x => mem_image_of_mem tr (mem_univ (e x).val),?_⟩
    intro S sub cover
    have rows (a : S) : ∃ v, tr v = a.val := by
      obtain ⟨v,_,b⟩ := mem_image.mp (sub a.property)
      exact ⟨v,b⟩
    choose r hr using rows
    have d : Dominates (closed G) (univ.image r) U := by
      intro y m
      obtain ⟨i,t⟩ := e.surjective (⟨y,m⟩ : U)
      obtain ⟨a,b,u⟩ := cover i trivial
      let j : S := ⟨a,b⟩
      have z : i ∈ tr (r j) := by rw [hr];exact u
      have w := (mem_filter.mp z).2
      rw [t] at w
      exact ⟨_,mem_image_of_mem r (mem_univ j),w⟩
    rw [← rank]
    exact (gamma_le d).trans (card_image_le.trans_eq (by simp))
  obtain ⟨B,le,sat⟩ := extend F valid
  have bound : (sys B sat.1).Bound 4 := by
    by_cases big : 3 ≤ (isolated B).card
    · exact threeIsolated sat big
    exact ok B sat (by omega)
  let label (v : V) : X ⊕ Finset X :=
    if m : v ∈ U then .inl (e.symm ⟨v,m⟩) else .inr (tr v)
  have on (u : U) : label u.val = .inl (e.symm u) := by simp [label,u.property]
  apply System.productOfBound _ _ (inherit valid sat.1 le bound) G J U R label
  · exact fun x => ⟨_,(e x).property,by rw [on,e.symm_apply_apply]⟩
  · intro v u x t a
    have z : (e x).val = u := by
      unfold label at t
      split at t
      next m => rw [← Sum.inl.inj t,e.apply_symm_apply]
      next => contradiction
    by_cases m : v ∈ U
    · rw [show label v = .inl (e.symm ⟨v,m⟩) from on ⟨v,m⟩]
      change x ∈ tr (e (e.symm ⟨v,m⟩)).val
      rw [e.apply_symm_apply]
      exact mem_filter.mpr ⟨mem_univ _,by rw [z];exact a⟩
    · rw [show label v = .inr (tr v) from dif_neg m]
      exact ⟨mem_image_of_mem tr (mem_univ v),mem_filter.mpr ⟨mem_univ _,by rw [z];exact a⟩⟩

variable {F : Frame X}
theorem fourCover [Nonempty X] (h : Saturated F) :
    ∃ S ⊆ F.2, S.card = 4 ∧ Covers S (fun _ => True) := by
  let x := Classical.arbitrary X
  obtain ⟨a,m,t⟩ := exists_maximal (show F.2.Nonempty from ⟨_,h.1.2.2.1 x⟩)
  obtain ⟨y,n⟩ : ∃ y, y ∉ a := by
    by_contra! all
    have p := h.1.2.2.2 {a} (singleton_subset_iff.mpr m)
      (fun z _ => ⟨a,mem_singleton_self _,all z⟩)
    simp at p
  have no : insert y a ∉ F.2 := fun b => n ((t b (subset_insert ..)) (mem_insert_self ..))
  obtain ⟨S,k,l,c⟩ := missing h _ no
  have sub := insert_subset m (insert_subset (h.1.2.2.1 y) k)
  have cov : Covers (insert a (insert (F.1 y) S)) (fun _ => True) := by
    intro i _
    by_cases q : i ∈ insert y a
    · rcases mem_insert.mp q with rfl|p
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),h.1.1 _⟩
      exact ⟨_,mem_insert_self ..,p⟩
    obtain ⟨b,u,v⟩ := c i q
    exact ⟨b,mem_insert_of_mem (mem_insert_of_mem u),v⟩
  exact ⟨_,sub,le_antisymm ((card_insert_le ..).trans (by
    have := card_insert_le (F.1 y) S;omega)) (h.1.2.2.2 _ sub cov),cov⟩

abbrev Vertex (X : Type) := X ⊕ Finset X
def link (F : Frame X) : Vertex X → Vertex X → Prop
  | .inl i, .inl j => j ∈ F.1 i
  | .inr a, .inl j => a ∈ F.2 ∧ j ∈ a
  | .inl j, .inr a => a ∈ F.2 ∧ j ∈ a
  | .inr a, .inr b => a = b

omit [Fintype X] in
theorem symmetric (h : Valid F) : ∀ u v, link F u v → link F v u := by
  rintro (i|a) (j|b) t
  · exact h.2.1 i j t
  · exact t
  · exact t
  · exact Eq.symm t

def graph (F : Frame X) (h : Valid F) := graphOf (link F) (symmetric h)
def goal (X : Type) [Fintype X] : Finset (Vertex X) := univ.image Sum.inl

omit [Fintype X] in
theorem links (h : Valid F) : closed (graph F h) = link F :=
  restore (by rintro (i|a);exact h.1 i;exact rfl) (symmetric h)

theorem rankGraph [Nonempty X] (h : Saturated F) :
    gamma (closed (graph F h.1)) (goal X) = 4 := by
  rw [links]
  apply le_antisymm
  · obtain ⟨S,sub,b,c⟩ := fourCover h
    have d : Dominates (link F) (S.image Sum.inr) (goal X) := by
      intro u m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      obtain ⟨a,p,z⟩ := c i trivial
      exact ⟨_,mem_image_of_mem Sum.inr p,sub p,z⟩
    exact (gamma_le d).trans (card_image_le.trans_eq b)
  · obtain ⟨D,e,d⟩ := gamma_realized
      (show ∀ v, link F v v by rintro (i|a);exact h.1.1 i;exact rfl) (goal X)
    let f : Vertex X → Finset X := Sum.elim F.1
      (fun a => if a ∈ F.2 then a else F.1 (Classical.arbitrary X))
    rw [← e]
    apply le_trans _ (show (D.image f).card ≤ D.card from card_image_le)
    apply h.1.2.2.2
    · intro a m
      obtain ⟨v,_,rfl⟩ := mem_image.mp m
      cases v with
      | inl i => exact h.1.2.2.1 i
      | inr a =>
        change (if a ∈ F.2 then a else _) ∈ F.2
        split
        · assumption
        · exact h.1.2.2.1 _
    · intro x _
      obtain ⟨v,m,t⟩ := d (.inl x) (mem_image_of_mem _ (mem_univ x))
      refine ⟨_,mem_image_of_mem f m,?_⟩
      cases v with
      | inl i => exact t
      | inr a =>
        change a ∈ F.2 ∧ x ∈ a at t
        simpa [f,t.1] using t.2

theorem necessary [Nonempty X] (g : Claim (Fintype.card X)) : Test X := by
  intro B h _ D cov
  letI := D.fin
  let V := Vertex X
  let L (z : D.H) : Finset V :=
    ((D.A z).image Sum.inl) ∪ ((D.B z).image Sum.inr)
  let P (z : D.H) := (L z).image (fun i => (i,z))
  let W := univ.biUnion P
  have mem (v : V) (z : D.H) (m : v ∈ L z) : (v,z) ∈ W :=
    mem_biUnion.mpr ⟨z,mem_univ _,mem_image_of_mem _ m⟩
  have cost : W.card ≤ D.cost := by
    change _ ≤ (∑ z, (D.A z).card) + ∑ z, (D.B z).card
    rw [← sum_add_distrib]
    exact card_biUnion_le.trans (monoSum fun _ _ => card_image_le.trans
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)))
  have count : (goal X).card = Fintype.card X := by
    rw [goal,card_image_of_injective _ (fun _ _ e => Sum.inl.inj e),card_univ]
  refine (g _ _ (graph B h.1) D.J _ _ count (rankGraph h)).trans ((gamma_le ?_).trans cost)
  rintro ⟨v,z⟩ m
  obtain ⟨t,r⟩ := mem_product.mp m
  obtain ⟨x,_,e⟩ := mem_image.mp t
  change Sum.inl x = v at e
  subst v
  rcases cov z r x with ⟨i,u,p⟩|⟨a,u,p⟩|⟨w,j,u⟩
  · exact ⟨_,mem (.inl i) z (mem_union_left _ (mem_image_of_mem _ u)),
      (cell ..).mpr (.inl ⟨rfl,by rw [links];exact p⟩)⟩
  · exact ⟨_,mem (.inr a) z (mem_union_right _ (mem_image_of_mem _ u)),
      (cell ..).mpr (.inl ⟨rfl,by rw [links];exact p⟩)⟩
  · exact ⟨_,mem (.inl x) w (mem_union_left _ (mem_image_of_mem _ u)),
      (cell ..).mpr (.inr ⟨.inr (D.J.symm j),rfl⟩)⟩

theorem nine : Claim 9 ↔ Test (Fin 9) :=
  ⟨fun g => necessary (by simpa using g),fun t => by simpa using sufficient t⟩
end
end Relative.Saturation
