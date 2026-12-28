import Mathlib.Data.Finset.Sum
import Relative.Universal
namespace Relative.System
open Finset SimpleGraph
open scoped Classical
variable {V X Y C H : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype H]
def Bound (F : System X Y) (p : ℕ) :=
  ∀ D : Stock X Y, D.Cover F → p * gamma (closed D.J) D.R ≤ D.cost


/-- Bridge to literal Cartesian products. External vertices may be numerous
and may map to either a real row or an exterior row with a larger trace. -/
theorem productOfBound (F : System X Y) (p : ℕ) (ok : F.Bound p)
    (G : SimpleGraph V) (J : SimpleGraph H) (U : Finset V) (R : Finset H)
    (label : V → X ⊕ Y)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim F.f F.g (label v) x) :
    p * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  obtain ⟨D,eq,cov⟩ := gamma_realized (self (G □ J)) (U ×ˢ R)
  let fiber := fun h => D.filter (fun o => o.2 = h)
  let M := fun h => (fiber h).image (fun o => label o.1)
  let A := fun h => (M h).toLeft
  let B := fun h => (M h).toRight
  let W : Stock X Y := ⟨H,inferInstance,J,R,A,B⟩
  have bound (h) : (A h).card + (B h).card ≤ (fiber h).card :=
    (card_toLeft_add_card_toRight (u := M h)).trans_le card_image_le
  have total : W.cost ≤ D.card := by
    have f : D.card = ∑ h, (fiber h).card :=
      card_eq_sum_card_fiberwise (f := Prod.snd) fun z _ => mem_univ z.2
    rw [f]
    change (∑ h, (A h).card) + (∑ h, (B h).card) ≤ _
    rw [← sum_add_distrib]
    exact monoSum fun h _ => bound h
  have mem (v h) (d : (v,h) ∈ D) : label v ∈ M h :=
    mem_image_of_mem (fun o : V × H => label o.1)
      (show (v,h) ∈ fiber h from mem_filter.mpr ⟨d,rfl⟩)
  rw [← eq]
  refine (ok W ?_).trans total
  intro h hh x
  obtain ⟨u,hu,f⟩ := onto x
  obtain ⟨⟨v,z⟩,d,b⟩ := cov (u,h) (mem_product.mpr ⟨hu,hh⟩)
  have direct (g : closed G v u) (m : label v ∈ M h) :
      (∃ i ∈ A h, F.f i x) ∨ ∃ j ∈ B h, F.g j x := by
    have a := hor v u x f g
    cases l : label v with
    | inl i =>
      rw [l] at m a
      exact .inl ⟨i,mem_toLeft.mpr m,a⟩
    | inr j =>
      rw [l] at m a
      exact .inr ⟨j,mem_toRight.mpr m,a⟩
  have same (e : z = h) (g : closed G v u) := direct g (e ▸ mem v z d)
  rcases (cell G J v u z h).mp b with ⟨e,g⟩|⟨e,rfl⟩
  · exact (same e g).elim Or.inl (fun a => .inr (.inl a))
  · rcases e with e|j
    · exact (same e (self _ _)).elim Or.inl (fun a => .inr (.inl a))
    · have t := mem v z d
      rw [f] at t
      exact .inr (.inr ⟨z,J.symm j,mem_toLeft.mpr t⟩)

theorem cartesian [Fintype X] [Fintype Y] (F : System X Y) (color : X → C)
    (pick : State X Y → Finset C → C) (fill : State X Y → Finset C → Finset C)
    (pass : (F.library color pick fill).Pass)
    (G : SimpleGraph V) (J : SimpleGraph H) (U : Finset V) (R : Finset H)
    (label : V → X ⊕ Y)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim F.f F.g (label v) x) :
    Fintype.card C * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  exact F.productOfBound _ (fun D h => F.universal color pick fill pass D h) G J U R label onto hor
end Relative.System
