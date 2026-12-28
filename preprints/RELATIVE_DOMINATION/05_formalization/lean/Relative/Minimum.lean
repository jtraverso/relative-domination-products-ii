import Mathlib.Data.Fintype.Option
import Relative.Table
namespace Relative
open Finset
open scoped Classical
noncomputable section
variable {X Y H : Type}

structure System (X Y : Type) where
  f : X → X → Prop
  g : Y → X → Prop
  refl : ∀ x, f x x

structure Stock (X Y : Type) where
  H : Type
  fin : Fintype H
  J : SimpleGraph H
  R : Finset H
  A : H → Finset X
  B : H → Finset Y

namespace Stock
variable (D : Stock X Y) (F : System X Y) (p : ℕ)
def Cover := ∀ v ∈ D.R, ∀ x,
  (∃ i ∈ D.A v, F.f i x) ∨ (∃ j ∈ D.B v, F.g j x) ∨ ∃ u, D.J.Adj v u ∧ x ∈ D.A u
def count (s : Finset H) (a : H → Finset X) := ∑ v ∈ s, (a v).card
def cost := @count X D.H (@univ _ D.fin) D.A + @count Y D.H (@univ _ D.fin) D.B
def exterior := @count Y D.H (@univ _ D.fin) D.B
def active := count D.R D.A
def edges := ((D.R ×ˢ D.R).filter (fun z => D.J.Adj z.1 z.2)).card
def Bad := D.Cover F ∧ D.cost < p * gamma (closed D.J) D.R

structure Minimal : Prop where
  bad : D.Bad F p
  first : ∀ W : Stock X Y, W.Bad F p → D.cost ≤ W.cost
  second : ∀ W : Stock X Y, W.Bad F p → W.cost = D.cost → D.exterior ≤ W.exterior
  third : ∀ W : Stock X Y, W.Bad F p → W.cost = D.cost → W.exterior = D.exterior →
    D.active ≤ W.active
  fourth : ∀ W : Stock X Y, W.Bad F p → W.cost = D.cost → W.exterior = D.exterior →
    W.active = D.active → D.edges ≤ W.edges

theorem minimize {Z : Type*} (q : Z → Prop) (f : Z → ℕ) (h : ∃ z, q z) :
    ∃ z, q z ∧ ∀ t, q t → f z ≤ f t := by
  have h' : ∃ n, ∃ z, q z ∧ f z = n := h.elim fun z g => ⟨_,z,g,rfl⟩
  obtain ⟨z,b,e⟩ := Nat.find_spec h'
  exact ⟨z,b,fun t u => e.symm ▸ Nat.find_min' h' (show ∃ x, q x ∧ f x = f t from ⟨_,u,rfl⟩)⟩

theorem minimal (h : ∃ D : Stock X Y, D.Bad F p) : ∃ D : Stock X Y, D.Minimal F p := by
  obtain ⟨a,ha,f⟩ := minimize (fun d => d.Bad F p) cost h
  obtain ⟨b,⟨hb,eb⟩,g⟩ := minimize (fun d : Stock X Y => d.Bad F p ∧ d.cost = a.cost)
    exterior ⟨a,ha,rfl⟩
  obtain ⟨c,⟨hc,ec,tc⟩,j⟩ := minimize (fun d : Stock X Y =>
    d.Bad F p ∧ d.cost = a.cost ∧ d.exterior = b.exterior) active ⟨b,hb,eb,rfl⟩
  obtain ⟨d,⟨hd,ed,td,ld⟩,k⟩ := minimize (fun w : Stock X Y =>
    w.Bad F p ∧ w.cost = a.cost ∧ w.exterior = b.exterior ∧ w.active = c.active)
      edges ⟨c,hc,ec,tc,rfl⟩
  refine ⟨d,hd,?_,?_,?_,?_⟩
  · rw [ed];exact f
  · rw [td,ed];exact fun w h e => g w ⟨h,e⟩
  · rw [ld,ed,td];exact fun w h e t => j w ⟨h,e,t⟩
  · rw [ed,td,ld];exact fun w h e t l => k w ⟨h,e,t,l⟩

theorem balance (s : Finset H) (a b : H → Finset X) (v : H) (m : v ∈ s)
    (e : ∀ u, u ≠ v → b u = a u) :
    count s b + (a v).card = count s a + (b v).card := by
  have t : count (s.erase v) b = count (s.erase v) a :=
    sum_congr rfl fun u h => by rw [e u (mem_erase.mp h).1]
  unfold count at *
  rw [← add_sum_erase _ _ m,← add_sum_erase s (fun i => (a i).card) m,t]
  omega

theorem opt [Fintype H] (a : Option H → Finset X) :
    count univ a = (a none).card + count univ (fun v => a (some v)) := by
  have eq : (univ : Finset (Option H)) = insert none (univ.image some) := by
    ext x; cases x <;> simp
  unfold count
  rw [eq,sum_insert (by simp),sum_image (show Set.InjOn (@some H) _ from
    fun _ _ _ _ e => Option.some.inj e)]

theorem pull {I : Type} (G : SimpleGraph H) (K : SimpleGraph I)
    (r : H → I) (q : I → H) (S : Finset H) (T : Finset I)
    (maps : ∀ x ∈ S, r x ∈ T)
    (proj : ∀ z x, closed K z (r x) → closed G (q z) x) :
    gamma (closed G) S ≤ gamma (closed K) T := by
  obtain ⟨D,e,h⟩ := gamma_realized (self K) T
  rw [← e]
  refine (gamma_le (D := D.image q) ?_).trans card_image_le
  intro x hx
  obtain ⟨z,hz,f⟩ := h _ (maps _ hx)
  exact ⟨_,mem_image_of_mem q hz,proj _ _ f⟩

end Stock
end
end Relative
