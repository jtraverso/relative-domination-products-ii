import Relative.Family
namespace Relative
open Finset SimpleGraph
variable {a : ℕ}

theorem extendProfile (p : Profiles a) :
    ∃ e : Edge a, ∀ x, matchesRow p x → joined (out e) (real x) := by
  by_cases h : 0 < grp p.2
  · exact ⟨pair p.1 0 p.2 h, fun _ e => Or.inr e⟩
  · have t : grp p.2 < grp 34 := by rw [show grp 34 = 2 by decide]; omega
    exact ⟨pair p.1 p.2 34 t, fun _ e => Or.inl e⟩

theorem access (v : V a) : ∃ e : Edge a, joined (out e) v := by
  cases v with
  | inr e => exact ⟨e,trivial⟩
  | inl x =>
    obtain ⟨e,f⟩ := extendProfile (port x)
    exact ⟨e,f x ⟨rfl,refl _⟩⟩

theorem reach (x y : V a) (h : joined x y) : (family a).Reachable x y := by
  by_cases e : x = y
  · subst y; exact .refl _
  exact Adj.reachable (show (family a).Adj x y from ⟨e,h⟩)

theorem connected (ha : 0 < a) : (family a).Connected := by
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨real (⟨0,ha⟩,0)⟩
  intro x y
  obtain ⟨p,b⟩ := access x
  obtain ⟨q,c⟩ := access y
  exact (reach _ _ (symmetric _ _ b)).trans
    ((reach (out p) (out q) trivial).trans (reach _ _ c))

def tint (x : T) : Fin 3 := Fin.ofNat 3
  ([0,0,0,0,1,0,2,2,1,2,1,0,0,0,0,1,0,2,2,1,2,1,0,0,0,1,1,0,0,2,1][x.val]!)
def tone : V a → Fin 3
  | .inl x => tint x.2
  | .inr _ => 0

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem similar : ∀ x y : T, grp (personal x) = grp (personal y) →
    tint x = tint y → ∃ p : P, touches p x ∧ touches p y := by decide +kernel

theorem meet (x y : V a) (t : tone x = tone y) :
    ∃ v, joined v x ∧ joined v y := by
  rcases x with x|e
  · rcases y with y|e
    · rcases lt_trichotomy (key (port x)) (key (port y)) with lt|eq|gt
      · exact ⟨out ⟨(port x,port y),lt⟩,.inl ⟨rfl,refl _⟩,.inr ⟨rfl,refl _⟩⟩
      · have a1 := bound (personal x.2)
        have a2 := bound (personal y.2)
        change 3*x.1.val + grp (personal x.2) = 3*y.1.val + grp (personal y.2) at eq
        obtain ⟨p,hx,hy⟩ := similar x.2 y.2 (by omega) t
        obtain ⟨e,f⟩ := extendProfile (x.1,p)
        exact ⟨out e,f x ⟨rfl,hx⟩,f y ⟨Fin.ext (by dsimp; omega),hy⟩⟩
      · exact ⟨out ⟨(port y,port x),gt⟩,.inr ⟨rfl,refl _⟩,.inl ⟨rfl,refl _⟩⟩
    · obtain ⟨f,b⟩ := access (real x)
      exact ⟨out f,b,trivial⟩
  · obtain ⟨f,b⟩ := access y
    exact ⟨out f,trivial,b⟩

def Packing {W : Type*} (G : SimpleGraph W) (S : Finset W) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, closed G z x → closed G z y → x = y

theorem packingUpper (S : Finset (V a)) (pack : Packing (family a) S) : S.card ≤ 3 := by
  have inj : Set.InjOn (@tone a) (S : Set (V a)) := by
    intro x hx y hy t
    obtain ⟨z,f,g⟩ := meet x y t
    unfold Packing at pack; rw [traceEq] at pack
    exact pack x hx y hy z f g
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp)

def pick (j : Fin 3) : T := if j = 0 then 0 else if j = 1 then 8 else 9
theorem isolated : ∀ p : P, ∀ j k, touches p (pick j) → touches p (pick k) → j = k :=
  by decide +kernel

theorem packingLower (ha : 0 < a) : ∃ S, Packing (family a) S ∧ S.card = 3 := by
  let i : Fin a := ⟨0,ha⟩
  let f := fun j => real (i,pick j)
  have ki (x : Profiles a) (j) (h : matchesRow x (i,pick j)) : key x = 3*i.val := by
    have e : grp x.2 = pos (pick j) := h.2.1
    have l : ∀ k, pos (pick k) = 0 := by decide +kernel
    change x.1 = i ∧ _ at h
    simp [key,h.1,e,l]
  have uniq (j k) (z : V a) (h : joined z (f j)) (g : joined z (f k)) : j = k := by
    rcases z with x|e
    · exact isolated _ _ _ h.2 g.2
    · have d := e.property
      rcases h with h|h <;> rcases g with g|g
      · exact isolated _ _ _ h.2 g.2
      · rw [ki _ _ h,ki _ _ g] at d; omega
      · rw [ki _ _ h,ki _ _ g] at d; omega
      · exact isolated _ _ _ h.2 g.2
  classical
  refine ⟨univ.image f,?_,?_⟩
  · unfold Packing; rw [traceEq]
    intro x hx y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    exact fun z h g => congrArg f (uniq _ _ z h g)
  · have inj : Function.Injective f := fun j k h =>
      uniq j k (f j) (loops _) (by rw [h]; exact loops _)
    rw [card_image_of_injective _ inj]; simp

end Relative
