import Relative.NineCheck
namespace Relative.NineCheck
open OneBlock

abbrev R := Fin 2
abbrev K := Fin 2

def rot : R → V → V := fun i => match i.val with
  | 0 => id
  | _ => vec 1 0 7 3 4 5 6 2 8

theorem involution : ∀ i j, rot i (rot i j) = j := by decide
def turn (G : M) (i : R) : M := fun a b => G (rot i a) (rot i b)
def pick (k : K) : Color := if k.val = 0 then 1 else 2
/-- The first front conflicts with the other front for unlike choices.
For like choices, use the second tip of the other partition. -/
def second (G : M) (a b : K) : Mask :=
  fun v => if a = b then back (turn G 1) (pick b) 2 (rot 1 v)
    else front (pick b) (rot 1 v)

def cyclic (G : M) := (∀ i, check (turn G i) ∧ ¬risk (turn G i) 3) ∧
    ∀ a b, clash G (front (pick a)) (second G a b)
instance (G : M) : Decidable (cyclic G) := by unfold cyclic;infer_instance
end Relative.NineCheck
