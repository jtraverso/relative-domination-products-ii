import Relative.Words
import Relative.Product
namespace Relative.Four
open Bits Finset
abbrev X := Fin 9
abbrev C := Fin 4
def real := [97,98,228,24,24,39,71,132,256]
def K := real ++ [260,264,272,288,320,384]
def base (x : X) := real[x.val]!
def col (x : X) : C := Fin.ofNat 4 ([0,0,1,2,2,0,1,1,3][x.val]!)
variable {Y : Type} (g : Y → X → Prop)
def sys : System X Y where
  f i x := (base i).testBit x.val = true
  g := g
  refl := by decide +kernel

def Safe : Prop :=
  ∀ E : Finset Y, ∀ l : List ℕ, (∀ x ∈ l, x ∈ K) → E.card + l.length < 4 →
    ∃ x : X, ¬ (∃ j ∈ E, g j x) ∧ ¬ (∃ a ∈ l, a.testBit x.val = true)

def Rank : Prop :=
  ∀ E : Finset Y, ∀ l : List ℕ, (∀ x ∈ l, x ∈ real) → E.card + l.length < 4 →
    ∃ x : X, ¬ (∃ j ∈ E, g j x) ∧ ¬ (∃ a ∈ l, a.testBit x.val = true)

def Avoid : Prop :=
  ∀ j, ¬ (g j 3 ∧ g j 4 ∧ g j 5) ∧ ¬ (g j 2 ∧ g j 3 ∧ g j 4 ∧ g j 7)

def Light := Rank g ∧ Avoid g

def rows := List.finRange 9
def colors := List.finRange 4
def flag (x : X) := if x.val < 8 then input 17 x.val else 0
def ext (x : X) := input 17 (8+x.val)
def hor (x : X) :=
  anyW rows (fun i => if (base i).testBit x.val then flag i else 0) ||| ext x
def occ (c : C) := anyW rows (fun x => if col x = c then flag x else 0)
def miss (c : C) := anyW rows (fun x => if col x = c then neg 17 (hor x) else 0)
def vacant (c : C) := neg 17 (occ c ||| miss c)
def cost := rows.map flag
def total := colors.map (fun c => occ c ||| vacant c)

def short : List (List ℕ) := [[],[97],[98],[228],[24],[39],[71],[132],[256],
  [97,24],[97,132],[97,256],[98,24],[98,132],[98,256],[228,24],[228,71],
  [228,256],[24,39],[24,71],[24,132],[24,256],[39,132],[39,256],[71,132],[71,256]]
theorem shortOK : ∀ l ∈ short, ∀ x ∈ l, x ∈ real := by decide +kernel
def forbidden := (ext 3 &&& ext 4 &&& ext 5) ||| (ext 2 &&& ext 3 &&& ext 4 &&& ext 7)
def blocked (e : ℕ) :=
  if e = 0 then anyW rows ext else
    (if e = 1 then forbidden else 0) ||| anyW short (fun l => if e+l.length < 4 then
      neg 17 (anyW rows (fun x =>
        if ∃ a ∈ l, a.testBit x.val = true then 0 else neg 17 (ext x))) else 0)

def typeA := occ 0 &&& miss 0 &&& vacant 1 &&& vacant 3 &&& neg 17 (flag 5)
def typeB := occ 1 &&& miss 1 &&& vacant 0 &&& vacant 3 &&&
  neg 17 (flag 2) &&& neg 17 (flag 7)
def guardBad (e : ℕ) :=
  neg 17 (ge 17 cost (1-e+1)) &&&
  (if e ≤ 1 then full 17 else 0) &&&
  (neg 17 (ge 17 cost (1-e)) ||| occ 2 ||| vacant 2) &&&
  (hor 5 ||| (hor 2 &&& hor 7))
def violation (e : ℕ) :=
  neg 17 (blocked e) &&& neg 17 (ge 17 cost (4-e)) &&&
  (more 17 total cost (e+1) |||
    (more 17 total cost e &&& neg 17 (typeA ||| typeB)) ||| guardBad e)
theorem check : ∀ e : Fin 4, violation e.val = 0 := by decide +kernel
end Relative.Four
