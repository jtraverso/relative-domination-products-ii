import Relative.Bags
namespace Relative.Bags
open Bits Input
abbrev Row := Fin 11
abbrev Word := Row → ℕ

def left : Word := fun x => input 22 x.val
def right : Word := fun x => input 22 (11+x.val)
def both : Word := fun x => left x ||| right x
def reaches (g : Word) (l : List ℕ) :=
  neg 22 (anyW (List.finRange 11) (fun x =>
    if ∃ a ∈ l, a.testBit x.val = true then 0 else neg 22 (g x)))
def contained (g : Word) (a : ℕ) :=
  neg 22 (anyW (List.finRange 11) (fun x => if a.testBit x.val then 0 else g x))
def fits (g : Word) (xs : List ℕ) := anyW (baseList ++ xs) (contained g)
def covers := anyW three (reaches left) ||| anyW three (reaches right) |||
  anyW two (reaches both) ||| anyW coverList (fun xs => fits left xs &&& fits right xs)

set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
theorem exhaustive : covers = full 22 := by decide +kernel
end Relative.Bags
