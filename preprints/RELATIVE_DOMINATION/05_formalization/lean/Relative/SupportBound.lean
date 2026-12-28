import Relative.Product

namespace Relative.System
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V H X Y : Type} {F : System X Y} {p : ℕ}

/-- A finite set of projected placements suffices, even in an infinite graph. -/
theorem supportBound (ok : F.Bound p) (J : SimpleGraph H) (R : Finset H)
    (Q : Finset ((X ⊕ Y) × H))
    (cover : ∀ h ∈ R, ∀ x, (∃ l, (l,h) ∈ Q ∧ Sum.elim F.f F.g l x) ∨
      ∃ z, J.Adj h z ∧ (Sum.inl x,z) ∈ Q) :
    p * gamma (closed J) R ≤ Q.card := by
  let S := R ∪ Q.image Prod.snd
  let K := J.induce (S : Set H)
  let T := univ.filter (fun h : S => h.val ∈ R)
  have mono : gamma (closed J) R ≤ gamma (closed K) T := by
    obtain ⟨D,e,d⟩ := gamma_realized (self K) T
    rw [← e]
    apply le_trans _ (show (D.image Subtype.val).card ≤ D.card from card_image_le)
    apply gamma_le
    intro h r
    let y : S := ⟨h,mem_union_left _ r⟩
    obtain ⟨z,t,u⟩ := d y (mem_filter.mpr ⟨mem_univ _,r⟩)
    exact ⟨_,mem_image_of_mem _ t,u.imp (congrArg Subtype.val) id⟩
  let fib (h : H) := Q.filter (fun z => z.2 = h)
  let M (h : H) := (fib h).image Prod.fst
  let W : Stock X Y :=
    ⟨S,inferInstance,K,T,fun h => (M h.val).toLeft,fun h => (M h.val).toRight⟩
  have total : W.cost ≤ Q.card := by
    have eq : Q.card = ∑ h ∈ S, (fib h).card :=
      card_eq_sum_card_fiberwise (f := Prod.snd) (fun z b =>
        mem_union_right _ (mem_image_of_mem Prod.snd b))
    rw [eq,← sum_attach]
    change (∑ h : S, (M h.val).toLeft.card) + (∑ h : S, (M h.val).toRight.card) ≤ _
    rw [← sum_add_distrib]
    exact monoSum (fun h _ => (card_toLeft_add_card_toRight (u := M h.val)).trans_le card_image_le)
  have mem (l h) (b : (l,h) ∈ Q) : l ∈ M h :=
    mem_image_of_mem Prod.fst (show (l,h) ∈ fib h from mem_filter.mpr ⟨b,rfl⟩)
  refine (Nat.mul_le_mul_left p mono).trans ((ok W ?_).trans total)
  intro h r x
  rcases cover h.val (mem_filter.mp r).2 x with ⟨i|i,b,a⟩|⟨z,e,b⟩
  · exact .inl ⟨i,mem_toLeft.mpr (mem _ _ b),a⟩
  · exact .inr (.inl ⟨i,mem_toRight.mpr (mem _ _ b),a⟩)
  have m : z ∈ S := mem_union_right _ (mem_image_of_mem Prod.snd b)
  exact .inr (.inr ⟨⟨z,m⟩,e,mem_toLeft.mpr (mem _ _ b)⟩)

/-- Only the representatives of the targeted cells need to pass the service
tests. The label can depend on the column. Repeated projected pairs cost once. -/
theorem adaptive (ok : F.Bound p) (G : SimpleGraph V) (J : SimpleGraph H)
    (R : Finset H) (D : Finset (V × H)) (u : X → H → V) (label : V → H → X ⊕ Y)
    (served : ∀ h ∈ R, ∀ x, ∃ a ∈ D, closed (G □ J) a (u x h,h))
    (hor : ∀ h ∈ R, ∀ x v, (v,h) ∈ D → closed G v (u x h) →
      Sum.elim F.f F.g (label v h) x)
    (vert : ∀ h ∈ R, ∀ x z, (u x h,z) ∈ D → J.Adj h z →
      label (u x h) z = .inl x) :
    p * gamma (closed J) R ≤ (D.image fun a => (label a.1 a.2,a.2)).card := by
  apply supportBound ok
  intro h r x
  obtain ⟨⟨v,z⟩,d,b⟩ := served h r x
  have same (e : z = h) (g : closed G v (u x h)) : ∃ l,
      (l,h) ∈ D.image (fun a => (label a.1 a.2,a.2)) ∧ Sum.elim F.f F.g l x := by
    subst z
    exact ⟨_,mem_image_of_mem _ d,hor _ r _ _ d g⟩
  rcases (cell ..).mp b with ⟨e,g⟩|⟨e,rfl⟩
  · exact .inl (same e g)
  rcases e with e|e
  · exact .inl (same e (self _ _))
  refine .inr ⟨z,J.symm e,?_⟩
  rw [← vert _ r _ _ d (J.symm e)]
  exact mem_image_of_mem _ d

theorem representatives (ok : F.Bound p) (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (label : V → X ⊕ Y)
    (rows : ∀ x, ∃ u ∈ U, label u = .inl x ∧
      ∀ v, closed G v u → Sum.elim F.f F.g (label v) x) :
    p * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  choose u mem tag hit using rows
  obtain ⟨D,e,d⟩ := gamma_realized (self (G □ J)) (U ×ˢ R)
  rw [← e]
  exact (adaptive ok G J R D (fun x _ => u x) (fun v _ => label v)
    (fun _ r x => d _ (mem_product.mpr ⟨mem x,r⟩))
    (fun _ _ x v _ => hit x v) (fun _ _ x _ _ _ => tag x)).trans card_image_le
end
end Relative.System
