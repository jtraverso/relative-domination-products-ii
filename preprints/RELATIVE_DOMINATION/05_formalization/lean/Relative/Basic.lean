import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite

namespace Relative
open Finset SimpleGraph

variable {α β : Type*}
theorem monoSum {s : Finset α} {f g : α → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

-- Adapted from TwoDemands.Payment, Assembly and Graphs.
def Dominates (N : α → α → Prop) (D R : Finset α) : Prop :=
  ∀ x ∈ R, ∃ d ∈ D, N d x
variable {N : α → α → Prop}
/-- Relative domination number, using unrestricted centers. -/
noncomputable def gamma (N : α → α → Prop) (R : Finset α) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ D : Finset α, D.card = n ∧ Dominates N D R
    then Nat.find h else 0

theorem gamma_le {D R : Finset α} (d : Dominates N D R) : gamma N R ≤ D.card := by
  classical
  unfold gamma
  split
  · exact Nat.find_min' _ ⟨D,rfl,d⟩
  · exact Nat.zero_le _

theorem gamma_realized (refl : ∀ x, N x x) (R : Finset α) :
    ∃ D : Finset α, D.card = gamma N R ∧ Dominates N D R := by
  classical
  have h : ∃ n : ℕ, ∃ D : Finset α, D.card = n ∧ Dominates N D R :=
    ⟨_,R,rfl,fun x hx => ⟨x,hx,refl x⟩⟩
  unfold gamma
  rw [dif_pos h]
  exact Nat.find_spec h

theorem swapSum {s : Finset α} {t : Finset β} (f : α → β → ℕ) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha, sum_add_distrib, ih]

theorem sumTimes {s : Finset α} (f : α → ℕ) (k : ℕ) :
    (∑ i ∈ s, f i) * k = ∑ i ∈ s, f i * k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha, Nat.add_mul, ih]

def closed (G : SimpleGraph α) (x y : α) := x = y ∨ G.Adj x y
theorem self (G : SimpleGraph α) (x) : closed G x x := Or.inl rfl
theorem sym (G : SimpleGraph α) (x y) : closed G x y → closed G y x :=
  Or.imp Eq.symm (fun e => G.symm e)

def graphOf (N : α → α → Prop) (hs : ∀ x y, N x y → N y x) : SimpleGraph α where
  Adj x y := x ≠ y ∧ N x y
  symm := fun x y e => ⟨Ne.symm e.1,hs x y e.2⟩
  loopless := fun _ e => e.1 rfl

theorem restore {N : α → α → Prop} (hr : ∀ x, N x x) (hs : ∀ x y, N x y → N y x) :
    closed (graphOf N hs) = N := by
  funext x y
  apply propext
  change x = y ∨ x ≠ y ∧ N x y ↔ N x y
  by_cases e : x = y
  · subst y; simp [hr]
  simp [e]

theorem cell (G : SimpleGraph α) (J : SimpleGraph β) (u v : α) (c h : β) :
    closed (G □ J) (u,c) (v,h) ↔ (c = h ∧ closed G u v) ∨ (closed J c h ∧ u = v) := by
  simp only [closed,Prod.mk.injEq,boxProd_adj]
  tauto

theorem countPalettes [Fintype α] [Fintype β] (R : Finset α)
    (D : α → Finset β) (covers : ∀ c, ∀ h ∈ R, ∃ z, c ∈ D z ∧ N z h) :
    Fintype.card β * gamma N R ≤ ∑ h, (D h).card := by
  classical
  let S (c : β) := univ.filter (fun z => c ∈ D z)
  have b (c : β) : gamma N R ≤ (S c).card := by
    apply gamma_le
    intro h hr
    obtain ⟨z,hz,n⟩ := covers c h hr
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,n⟩
  calc
    _ = ∑ _c : β, gamma N R := by simp
    _ ≤ ∑ c : β, (S c).card := monoSum fun c _ => b c
    _ = ∑ c : β, ∑ z : α, if c ∈ D z then 1 else (0 : ℕ) := by
      apply sum_congr rfl; intro c _
      rw [← sum_filter]; simp [S]
    _ = _ := by
      rw [swapSum]
      apply sum_congr rfl; intro z _
      rw [← sum_filter]
      simp

/-- Rational weights are expressed over a common denominator. -/
theorem transfer {I O : Type*} [Fintype I] (stock : Finset O) (uses : I → O → Prop)
    [∀ i, DecidablePred (uses i)] (r w : I → ℕ) (k d : ℕ)
    (need : ∀ i, r i * k ≤ (stock.filter (uses i)).card)
    (load : ∀ o ∈ stock, (∑ i, if uses i o then w i else 0) ≤ d) :
    (∑ i, w i * r i) * k ≤ stock.card * d := by
  calc
    _ = ∑ i, w i * (r i * k) := by rw [sumTimes]; simp [Nat.mul_assoc]
    _ ≤ ∑ i, w i * (stock.filter (uses i)).card :=
      monoSum fun i _ => Nat.mul_le_mul_left _ (need i)
    _ = ∑ i, ∑ o ∈ stock, if uses i o then w i else 0 := by
      apply sum_congr rfl; intro i _
      rw [← sum_filter]; simp [Nat.mul_comm]
    _ ≤ _ := by
      rw [swapSum]
      exact (monoSum load).trans_eq (by simp)

end Relative
