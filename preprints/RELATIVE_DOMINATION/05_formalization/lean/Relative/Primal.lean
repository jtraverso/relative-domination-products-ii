import Relative.Weights
namespace Relative
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def side0 (j : Fin 131) : P := Fin.ofNat 49
  ([
   0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,5,5,5,5,5,5,
   5,5,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,12,12,12,12,
   12,12,12,12,12,12,12,12,13,13,13,13,13,13,13,13,13,13,13,13,14,14,
   14,14,14,14,14,14,15,15,15,15,15,15,15,15,16,16,16,16,16,16,16,16,
   16,16,16,16,17,17,17,17,17,17,17,17,17,17,17,17,18,18,18,18,22,22,
   22,22,22,22,22,22,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28
  ][j.val]!)
def side1 (j : Fin 131) : P := Fin.ofNat 49
  ([
   28,29,29,29,29,29,29,29,29,29,29,29,29,30,30,30,30,30,30,30,30,30,
   30,30,30,31,31,31,31,31,31,31,31,32,32,32,32,32,32,32,32,33,33,33,
   33,33,33,33,33,33,33,33,33,36,36,36,36,36,36,36,36,36,36,36,36,38,
   38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,39,39,39,39,39,
   39,39,39,39,39,39,39,40,40,40,40,40,40,40,40,40,40,40,40,44,44,44,
   44,44,44,45,45,45,45,45,45,48,48,48,48,48,48,48,48,48,48,48,48
  ][j.val]!)

theorem orderOK : ∀ j, grp (side0 j) < grp (side1 j) := by decide +kernel

def supplies (x : T) := univ.filter fun j : Fin 131 =>
  touches (side0 j) x ∨ touches (side1 j) x

theorem enough : ∀ x, 24 ≤ (supplies x).card := by decide +kernel

variable {a : ℕ}
def chooseSite (z : Fin a × Fin 131) : V a :=
  out (pair z.1 _ _ (orderOK z.2))

theorem primal (a : ℕ) : Multi (@chooseSite a) 24 := by
  rintro (⟨i,x⟩|e)
  · let g := fun j : Fin 131 => (i,j)
    have inj : Function.Injective g := fun _ _ h => (Prod.mk.inj h).2
    refine (enough x).trans ?_
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hj).2 with t|t
    · exact Or.inl ⟨rfl,t⟩
    · exact Or.inr ⟨rfl,t⟩
  · let g := fun j : Fin 131 => (e.val.1.1,j)
    have inj : Function.Injective g := fun _ _ h => (Prod.mk.inj h).2
    have l : 24 ≤ (univ.image g).card := by rw [card_image_of_injective _ inj];simp
    exact l.trans (card_le_card fun z _ => mem_filter.mpr ⟨mem_univ _,trivial⟩)

theorem exactFraction (a : ℕ) :
    Multi (@chooseSite a) 24 ∧ Fintype.card (Fin a × Fin 131) = 131*a ∧
    ∀ (O : Type) [Fintype O] (f : O → V a) (k : ℕ), Multi f k →
      (131*a)*k ≤ Fintype.card O * 24 :=
  ⟨primal a,by simp [Fintype.card_prod,Nat.mul_comm],fun _ _ _ _ h => dual _ _ h⟩
end Relative
