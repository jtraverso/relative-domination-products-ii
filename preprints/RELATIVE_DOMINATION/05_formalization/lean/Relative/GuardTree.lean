import Relative.GuardTable
namespace Relative.Packets
open ShapeTree
inductive Branch where
  | cut (i j : I) (a b : Branch)
  | swap (i j : I)
  | better (p : I → I)
  | big (i a b c : I)
  | pair (i j a : I)
  | closed (i : I)
  | force (i j a b : I)
  | found (k : Index)
  | cycle

def fits (L H : M 8) (i j a : I) :=
  L a j && decide (∀ k, H i k = true → L a k = true)

def exactBox (L H P : M 8) := decide (∀ i j, L i j = P i j ∧ H i j = P i j)

def verify (L H : M 8) : Branch → Bool
  | .cut i j a b => verify L (less H i j) a && verify (more L i j) H b
  | .swap i j => decide (Score H Eight.order < Score (relabel L (ShapeTree.swap i j)) Eight.order)
  | .better p => decide ((∀ i j, p i = p j → i = j) ∧
      Score H Eight.order < Score (relabel L p) Eight.order)
  | .big i a b c => decide (∀ k, L i k = true ∨ k = a ∨ k = b ∨ k = c)
  | .pair i j a => decide (∀ k, L i k = true ∨ L j k = true ∨ k = a)
  | .closed i => decide (∀ j, H i j = true → ∀ k, H j k = true → L i k = true)
  | .force i j a b => !H i j && fits L H i j a && fits L H j i b
  | .found k => exactBox L H (graph k)
  | .cycle => exactBox L H (Eight.graph 0)
end Relative.Packets
