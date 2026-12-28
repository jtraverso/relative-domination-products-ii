import Relative.Family
namespace Relative
open Finset

def weight (x : T) : ℕ :=
  [4,2,0,6,0,6,4,4,0,8,12,4,2,0,6,0,6,4,4,0,8,12,6,3,0,6,6,3,3,6,6][x.val]!
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
theorem mass : ∑ x, weight x = 131 := by decide +kernel
theorem allowed : ∀ p, (∑ x, if touches p x then weight x else 0) ≤ 12 := by decide +kernel

theorem sumPairs {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℕ) :
    ∑ z, f z = ∑ i, ∑ j, f (i,j) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ)
    (fun z _ => mem_univ z.1) f]
  apply sum_congr rfl
  intro i _
  symm
  refine sum_bij (fun j _ => (i,j)) (fun j _ => mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (fun _ _ _ _ h => (Prod.mk.inj h).2) ?_ (fun _ _ => rfl)
  rintro ⟨j,x⟩ h
  exact ⟨x,mem_univ _,Prod.ext (mem_filter.mp h).2.symm rfl⟩

variable {a : ℕ}
instance (p : Profiles a) (x : Rows a) : Decidable (matchesRow p x) := by
  unfold matchesRow; infer_instance

instance (v w : V a) : Decidable (joined v w) := by
  cases v <;> cases w <;> simp only [joined] <;> infer_instance

theorem profileMass (p : Profiles a) :
    (∑ x, if matchesRow p x then weight x.2 else 0) ≤ 12 := by
  rw [sumPairs]
  have h : ∀ i ∈ (univ : Finset (Fin a)), i ≠ p.1 →
      (∑ j : T, if matchesRow p (i,j) then weight j else 0) = 0 := by
    intro i _ e
    simp [matchesRow,Ne.symm e]
  rw [sum_eq_single_of_mem p.1 (mem_univ _) h]
  simpa [matchesRow] using allowed p.2

theorem siteMass (v : V a) :
    (∑ x, if joined v (real x) then weight x.2 else 0) ≤ 24 := by
  cases v with
  | inl x => exact (profileMass (port x)).trans (by decide)
  | inr e =>
    refine le_trans ?_ (Nat.add_le_add (profileMass e.val.1) (profileMass e.val.2))
    rw [← sum_add_distrib]
    apply monoSum
    intro x _
    simp only [real,joined]
    split_ifs <;> first | omega | tauto

/-- A rational cover is a finite multiset of vertices with common denominator k. -/
def Multi {O : Type*} [Fintype O] (f : O → V a) (k : ℕ) :=
  ∀ v, k ≤ (univ.filter fun o => joined (f o) v).card

theorem dual {O : Type*} [Fintype O] (f : O → V a) (k : ℕ) (h : Multi f k) :
    (131*a)*k ≤ Fintype.card O * 24 := by
  have q := transfer (univ : Finset O) (fun x o => joined (f o) (real x))
    (fun _ => 1) (fun x => weight x.2) k 24 (fun x => by simpa using h (real x))
    (fun o _ => siteMass (f o))
  rw [sumPairs] at q
  simpa [mass,Nat.mul_comm] using q
end Relative
