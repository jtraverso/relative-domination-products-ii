import Relative.SevenTable
namespace Relative.Packets.Short
open ShapeTree
inductive Node where
  | cut (i j : I) (a b : Node)
  | swap (i j : I)
  | better (p : I → I)
  | big (i a b : I)
  | two (i j a u v b : I)
  | pair (i j : I)
  | closed (i : I)
  | force (i j a b : I)
  | found (k : Idx)
  | cycle

def cover (L : M 8) (i j a : I) := decide (∀ k, L i k = true ∨ L j k = true ∨ k = a)

def check (L H : M 8) : Node → Bool
  | .cut i j a b => check L (less H i j) a && check (more L i j) H b
  | .swap i j => decide (Score H Eight.order < Score (relabel L (ShapeTree.swap i j)) Eight.order)
  | .better p => decide ((∀ i j, p i = p j → i = j) ∧
      Score H Eight.order < Score (relabel L p) Eight.order)
  | .big i a b => decide (∀ k, L i k = true ∨ k = a ∨ k = b )
  | .pair i j => decide (∀ k, L i k = true ∨ L j k = true)
  | .two i j a u v b => !(a == b) && cover L i j a && cover L u v b
  | .closed i => decide (∀ j, H i j = true → ∀ k, H j k = true → L i k = true)
  | .force i j a b => !H i j && fits L H i j a && fits L H j i b
  | .found k => exactBox L H (matrix k)
  | .cycle => exactBox L H (Eight.graph 0)
end Relative.Packets.Short
