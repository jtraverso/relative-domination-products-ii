import Relative.Words
import Relative.Models
import Relative.Product
namespace Relative.FreeFive
open Bits Finset
abbrev X := Fin 11
abbrev C := Fin 5
def base (x : X) := Relative.base (Fin.ofNat 17 x.val)
def col (x : X) := Fin.ofNat 5 ([0,0,0,1,1,2,2,3,4,3,4][x.val]!)
variable {Y : Type} (g : Y → X → Prop)
def sys : System X Y where
  f i x := (base i).testBit x.val = true
  g := g
  refl := by decide +kernel

def Safe : Prop :=
  ∀ E : Finset Y, ∀ l : List ℕ, (∀ x ∈ l, x ∈ Input.baseList) → E.card + l.length < 5 →
    ∃ x : X, ¬ (∃ j ∈ E, g j x) ∧ ¬ (∃ a ∈ l, a.testBit x.val = true)

def rows := List.finRange 11
def colors := List.finRange 5
def flag (x : X) := if x.val < 9 then input 20 x.val else 0
def ext (x : X) := input 20 (9+x.val)
def hor (x : X) :=
  anyW rows (fun i => if (base i).testBit x.val then flag i else 0) ||| ext x
def occ (c : C) := anyW rows (fun x => if col x = c then flag x else 0)
def miss (c : C) := anyW rows (fun x => if col x = c then neg 20 (hor x) else 0)
def vacant (c : C) := neg 20 (occ c ||| miss c)
def cost := rows.map flag
def total := colors.map (fun c => occ c ||| vacant c)

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
def short : List (List ℕ) := [[],[15], [39], [25], [98], [384], [640], [1280], [1040], [576], [193], [316], [15, 96], [15, 384], [15, 640], [15, 1280], [15, 1040], [15, 576], [15, 193], [7, 316], [39, 384], [39, 640], [39, 1280], [39, 1040], [39, 576], [39, 193], [25, 98], [25, 640], [25, 1280], [25, 576], [98, 384], [98, 640], [98, 1280], [98, 1040], [98, 316], [384, 1040], [384, 576], [576, 193], [1040, 316], [640, 1280], [640, 1040], [640, 316], [1280, 576], [1280, 193], [1040, 576], [1040, 193], [576, 316], [193, 316], [15, 96, 640], [15, 96, 1280], [15, 96, 1040], [15, 384, 1040], [15, 384, 576], [7, 1040, 316], [15, 640, 1280], [15, 640, 1040], [7, 640, 316], [15, 1280, 576], [15, 1280, 193], [15, 1040, 576], [15, 1040, 193], [7, 576, 316], [98, 193, 316], [39, 384, 1040], [39, 384, 576], [39, 640, 1280], [39, 640, 1040], [39, 1280, 576], [39, 1280, 193], [39, 1040, 576], [39, 1040, 193], [25, 98, 640], [25, 98, 1280], [25, 640, 1280], [25, 1280, 576], [98, 384, 1040], [98, 1040, 316], [98, 640, 1280], [98, 640, 1040], [98, 640, 316], [384, 1040, 576], [1280, 576, 193], [1040, 576, 193], [576, 193, 316], [640, 1040, 316], [1040, 576, 316], [1040, 193, 316]]
theorem shortOK : ∀ l ∈ short, ∀ x ∈ l, x ∈ Input.baseList := by decide +kernel

def blocked (e : ℕ) :=
  if e = 0 then anyW rows ext else
    anyW short (fun l => if e+l.length < 5 then
      neg 20 (anyW rows (fun x =>
        if ∃ a ∈ l, a.testBit x.val = true then 0 else neg 20 (ext x))) else 0)

def twin := (flag 7 &&& miss 3 &&& vacant 4) ||| (flag 8 &&& miss 4 &&& vacant 3)
def tight := (flag 7 &&& flag 0 &&& vacant 1) |||
  (flag 8 &&& flag 1 &&& vacant 2) ||| (flag 8 &&& flag 0 &&& vacant 1) |||
  (flag 8 &&& flag 5 &&& vacant 0)
def shape (e : ℕ) :=
  (if 1 ≤ e then full 20 else 0) &&& ge 20 cost (3-e) &&& twin &&&
  (if e = 1 then ge 20 cost 3 ||| tight else full 20)
def violation (e : ℕ) :=
  neg 20 (blocked e) &&& neg 20 (ge 20 cost (5-e)) &&&
  (more 20 total cost (e+1) ||| (more 20 total cost e &&& neg 20 (shape e)))

theorem check : ∀ e : Fin 5, violation e.val = 0 := by decide +kernel
end Relative.FreeFive
