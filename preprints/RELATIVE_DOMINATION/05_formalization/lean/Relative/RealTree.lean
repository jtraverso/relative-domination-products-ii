import Relative.RealData
import Relative.ShapeTree
namespace Relative.NineCheck
open ShapeTree
abbrev C4 := Fin 4
def top (i : C4) : V := ⟨i.val,by omega⟩
def bot (i : C4) : V := ⟨i.val+4,by omega⟩
def pos : V → C4 := vec 0 1 2 3 0 1 2 3 0
def change (i j : C4) (x : V) : V :=
  if x.val < 4 then top (swap i j (pos x)) else
  if x.val < 8 then bot (swap i j (pos x)) else 8

def order : Order 9 := [(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8),
  (4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def floorM := mat (vec 17 34 68 136 17 34 68 136 256)
def ceilM := mat (vec 287 303 335 399 497 498 500 504 511)

inductive Branch where
  | cut (i j : V) (a b : Branch)
  | none
  | tri (i : C4)
  | big (i : V) (f : Fin 6 → V)
  | dom (i j k : V)
  | swap (i j : C4)
  | found (t : Index) (f : V → V)

def six (a b c d e f : V) (i : Fin 6) : V := match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def valid (L H : M) : Branch → Bool
  | .cut i j a b => valid L (less H i j) a && valid (more L i j) H b
  | .none => decide (∀ i, H (top i) 8 = false)
  | .tri i => L (top i) 8 && L (bot i) 8
  | .big i f => decide ((∀ j k, f j = f k → j = k) ∧ ∀ j, L i (f j) = true)
  | .dom i j k => decide (∀ v, L i v = true ∨ L j v = true ∨ L k v = true)
  | .swap i j => decide (Score H order < Score (relabel L (change i j)) order)
  | .found t f => decide ((∀ j k, f j = f k → j = k) ∧
      ∀ i j, L (f i) (f j) = graph t i j ∧ H (f i) (f j) = graph t i j)
end Relative.NineCheck
