import Relative.AnchorBounds
import Relative.StaticGraph

namespace Relative.AnchorTree
open Static Finset

def limit (h : ℕ) (A : Finset P) := A.card ≤ h

theorem noRule : ¬ ∃ f : Finset P → Finset C, Rule real hit (limit 3) f := by
  intro h
  obtain ⟨K,k⟩ := (characterization real hit (limit 3)
    (by simp [limit]) (by simp [limit])).mp h
  exact noFive K k

/-- One finite instance defeats every choice of palettes, including
choices made after seeing the graph and arbitrary off-target palettes. -/
theorem singleInstance :
    ∃ (V : Type) (_ : Fintype V) (J : SimpleGraph V) (R : Finset V) (A : V → Finset P),
      (∀ v, (A v).card ≤ 3) ∧ Served real hit J R A ∧
      ∀ q : V → Finset C, ¬ Uniform J R A q := by
  classical
  have zero : limit 3 ∅ := by simp [limit]
  have one : ∀ x, limit 3 {real x} := by simp [limit]
  exact ⟨Vertex X P,inferInstance,graph X P,targets real hit (limit 3),placement real hit (limit 3),
    admissible real hit (limit 3) zero one,served real hit (limit 3),
    fun _ u => noRule (recoverUniform real hit (limit 3) one u)⟩

theorem threshold (h : ℕ) :
    (∃ f : Finset P → Finset C, Global real hit (limit h) f) ↔ h ≤ 2 := by
  constructor
  · rintro ⟨f,g⟩
    by_contra bad
    have l : Global real hit (limit 3) f := by
      intro V _ J R A t
      exact g V J R A (fun v => (t v).trans (by omega))
    exact noRule ⟨f,(globalIff real hit (limit 3) (by simp [limit])
      (by simp [limit]) f).mp l⟩
  · intro low
    obtain ⟨f,q⟩ := (characterization real hit (limit 2)
      (by simp [limit]) (by simp [limit])).mpr ⟨_,twoRows⟩
    exact ⟨f,fun V _ J R A t => Static.transfer real hit (limit 2) q V J R A
      (fun v => (t v).trans low)⟩

theorem unrestricted :
    (∃ K : Fin 4 → X → Prop, Anchors real hit (fun _ => True) K) ∧
    (∀ (D : Type) [Fintype D] (K : D → X → Prop),
      Anchors real hit (fun _ => True) K → Fintype.card D ≤ 4) := by
  refine ⟨⟨_,fourAny⟩,?_⟩
  intro D _ K a
  exact upper K ⟨a.1,a.2.1,fun m _ => a.2.2 m trivial⟩

/-- The five-color obstruction persists when arbitrary extra providers
are adjoined and the old incidences are retained. -/
theorem extension {Q : Type} [Fintype Q] (inc : P ↪ Q) (H : Q → X → Prop)
    (sub : ∀ p x, hit p x → H (inc p) x) :
    ¬ ∃ f : Finset Q → Finset C,
      Global (fun x => inc (real x)) H (fun a => a.card ≤ 3) f := by
  classical
  rintro ⟨f,g⟩
  have t : Global real hit (limit 3) (fun a => f (a.map inc)) := by
    intro V _ J R A valid cov
    let B := fun v => (A v).map inc
    have capacity : ∀ v, (B v).card ≤ 3 := by
      intro v;rw [show B v = _ from rfl,card_map];exact valid v
    have serves : Served (fun x => inc (real x)) H J R B := by
      intro v m x
      rcases cov v m x with ⟨p,b,u⟩|⟨w,e,d⟩
      · exact .inl ⟨_,mem_map.mpr ⟨p,b,rfl⟩,sub _ _ u⟩
      · exact .inr ⟨w,e,mem_map.mpr ⟨_,d,rfl⟩⟩
    have ok := g V J R B capacity serves
    exact ⟨fun v m => (ok.1 v m).trans_eq (card_map inc),ok.2⟩
  have low := (threshold 3).mp ⟨_,t⟩
  omega
end Relative.AnchorTree
