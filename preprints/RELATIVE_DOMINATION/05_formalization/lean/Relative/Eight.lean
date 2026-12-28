import Relative.ShapeTree
namespace Relative.Eight
open ShapeTree Three
abbrev V := Fin 8
def v {α : Type} (a b c d e f g h : α) : V → α := fun x => match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h
def order : Order 8 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]

def masks : ℕ → V → ℕ
  | 0 => (v 7 11 21 42 84 168 208 224)
  | 1 => (v 15 51 85 41 150 42 196 208)
  | 2 => (v 31 99 101 169 145 46 70 152)
  | 3 => (v 31 99 101 169 177 62 70 152)
  | 4 => (v 31 103 7 169 81 42 210 200)
  | 5 => (v 31 47 199 203 113 178 92 172)
  | _ => fun _ => 0

def graph (k : ℕ) : M 8 := fun i j => Nat.testBit (masks k i) j.val

def perm : ℕ → V → V
  | 0 => (v 3 5 7 1 6 4 2 0)
  | 1 => (v 2 5 7 0 6 3 4 1)
  | 2 => (v 0 1 3 2 5 4 6 7)
  | 3 => (v 0 2 1 3 4 6 5 7)
  | 4 => (v 2 4 6 7 0 1 3 5)
  | 5 => (v 1 4 5 0 6 2 7 3)
  | 6 => (v 1 5 6 0 4 3 7 2)
  | 7 => (v 1 4 5 6 0 2 3 7)
  | 8 => (v 1 4 5 0 6 2 7 3)
  | 9 => (v 1 6 4 5 0 3 2 7)
  | 10 => (v 1 0 4 5 6 2 3 7)
  | 11 => (v 1 0 4 5 6 2 3 7)
  | 12 => (v 0 3 4 1 2 6 7 5)
  | 13 => (v 0 2 3 1 4 5 7 6)
  | 14 => (v 0 1 2 4 3 6 5 7)
  | 15 => (v 1 2 0 5 6 7 3 4)
  | _ => id

def extra (k : ℕ) (L H : M 8) : Bool :=
  if h : k < 8 then decide (∀ j, H ⟨k,h⟩ j = true → j = ⟨k,h⟩)
  else if k < 14 then decide (∀ i j, L i j = graph (k-8) i j ∧ H i j = graph (k-8) i j)
  else decide ((∀ i j, perm (k-14) i = perm (k-14) j → i = j) ∧
    Score H order < Score (relabel L (perm (k-14))) order)
end Relative.Eight
