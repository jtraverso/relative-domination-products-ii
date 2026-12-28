import Relative.RingBound
namespace Relative.Packets
open Finset Saturation ShapeTree
def turn : I → I → I
  | ⟨0,_⟩ => Eight.v 0 1 2 3 4 5 6 7
  | ⟨1,_⟩ => Eight.v 1 3 0 5 2 7 4 6
  | ⟨2,_⟩ => Eight.v 3 5 1 7 0 6 2 4
  | ⟨3,_⟩ => Eight.v 5 7 3 6 1 4 0 2
  | ⟨4,_⟩ => Eight.v 7 6 5 4 3 2 1 0
  | ⟨5,_⟩ => Eight.v 6 4 7 2 5 0 3 1
  | ⟨6,_⟩ => Eight.v 4 2 6 0 7 1 5 3
  | ⟨7,_⟩ => Eight.v 2 0 4 1 6 3 7 5

theorem rotations : ∀ a b : I, ∃ d : I,
    (∀ i j, turn d i = turn d j → i = j) ∧
    (∀ i j, Eight.graph 0 (turn d i) (turn d j) = Eight.graph 0 i j) ∧
    (∀ i, i = 2 ∨ i = 6 → turn d i ≠ a ∧ turn d i ≠ b) := by
  decide +kernel

open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}
theorem ringTwoGaps (h : Saturated F) (l : F.1 x = {x}) (r : Ring F x)
    (a b : X) (s : ∀ y ∈ outside x, y ≠ a → y ≠ b → ({x,y} : Finset X) ∈ F.2) :
    (sys F h.1).Bound 4 := by
  obtain ⟨e,eq⟩ := r
  have pick (z : X) : ∃ i, ∀ j, (e j).val = z → j = i := by
    by_cases g : z = x
    · exact ⟨0,fun j d => ((mem_erase.mp (e j).property).1 (d.trans g)).elim⟩
    obtain ⟨i,rfl⟩ := allRows e z (mem_erase.mpr ⟨g,mem_univ _⟩)
    exact ⟨i,fun j m => e.injective (Subtype.ext m)⟩
  obtain ⟨i,u⟩ := pick a
  obtain ⟨j,v⟩ := pick b
  obtain ⟨d,f,q,w⟩ := rotations i j
  let t := Equiv.ofBijective (turn d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ m => f _ _ m,rfl⟩)
  refine Wheel.withPairs ⟨h,l⟩ (t.trans e) false ?_ ?_
  · rw [plain]
    funext y z
    change ShapeTree.entries F e (turn d y) (turn d z) = _
    rw [eq,q]
  intro k m
  exact s _ (e (turn d k)).property (fun z => (w k m).1 (u _ z))
    (fun z => (w k m).2 (v _ z))
end
end Relative.Packets
