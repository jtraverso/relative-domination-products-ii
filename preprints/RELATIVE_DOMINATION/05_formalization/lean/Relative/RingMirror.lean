import Relative.RingShift
namespace Relative.Packets
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

def reflect : I → I := Eight.v 7 5 6 3 4 1 2 0

theorem mirrorFacts :
    (∀ i, reflect (reflect i) = i) ∧
    (∀ i j, Eight.graph 0 (reflect i) (reflect j) = Eight.graph 0 i j) ∧
    (∀ i, i = 3 ∨ (lowIndex i ∧ i ≠ 2) ∨ (lowIndex (reflect i) ∧ reflect i ≠ 2)) := by
  unfold lowIndex
  decide +kernel

theorem orient : ∀ i : I, ∃ d : I, turn d 3 = i ∧ (∀ a b, turn d a = turn d b → a = b) ∧
    ∀ a b, Eight.graph 0 (turn d a) (turn d b) = Eight.graph 0 a b := by decide +kernel

theorem mirrored (h : Rim F x) (e : I ≃ outside x)
    (eq : ShapeTree.entries F e = Eight.graph 0)
    (r : ({x,(e 3).val} : Finset X) ∈ F.2) : (sys F h.sat.1).Bound 4 := by
  by_contra n
  have force (f : I ≃ outside x) (w : ShapeTree.entries F f = Eight.graph 0)
      (a : ({x,(f 3).val} : Finset X) ∈ F.2) :
      ∃ s ∈ F.2, ∀ j, lowIndex j → j ≠ 2 → (f j).val ∈ s := by
    by_contra g
    apply n
    refine Wheel.bound (x:=x) (F:=F) ⟨h,f,false,w.trans plain.symm,?_⟩
    rintro i (rfl|rfl)
    · exact fun s l b => g ⟨s,l,b⟩
    apply blockFrom h f false (w.trans plain.symm) 6 7 3 _ a
    unfold lowIndex
    decide
  let t : I ≃ I := ⟨reflect,reflect,mirrorFacts.1,mirrorFacts.1⟩
  obtain ⟨s,u,b⟩ := force e eq r
  obtain ⟨z,v,c⟩ := force (t.trans e) (by
    funext i j
    change ShapeTree.entries F e (reflect i) (reflect j) = _
    rw [eq,mirrorFacts.2.1]) (by
      change ({x,(e (reflect 3)).val} : Finset X) ∈ F.2
      rw [show reflect 3 = 3 by decide]
      exact r)
  have rank := h.sat.1.2.2.2 {s,z,{x,(e 3).val}}
    (insert_subset u (insert_subset v (singleton_subset_iff.mpr r))) (by
      intro y _
      by_cases d : y = x
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),mem_insert.mpr (.inl d)⟩
      obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
      rcases mirrorFacts.2.2 j with rfl|⟨p,q⟩|⟨p,q⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
          mem_insert_of_mem (mem_singleton_self _)⟩
      · exact ⟨_,mem_insert_self ..,b j p q⟩
      have y := c (reflect j) p q
      change (e (reflect (reflect j))).val ∈ z at y
      rw [mirrorFacts.1] at y
      exact ⟨_,mem_insert_of_mem (mem_insert_self ..),y⟩)
  exact absurd (rank.trans card_le_three) (by decide)

theorem ringCritical (h : Rim F x) (g : Ring F x) {y} (m : y ∈ K F x) :
    (sys F h.sat.1).Bound 4 := by
  obtain ⟨e,eq⟩ := g
  obtain ⟨i,rfl⟩ := allRows e y (mem_erase.mpr ⟨(mem_filter.mp m).2.1,mem_univ _⟩)
  obtain ⟨d,u,v,w⟩ := orient i
  let t := Equiv.ofBijective (turn d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ b => v _ _ b,rfl⟩)
  apply mirrored h (t.trans e)
  · funext a b
    change ShapeTree.entries F e (turn d a) (turn d b) = _
    rw [eq,w]
  change ({x,(e (turn d 3)).val} : Finset X) ∈ F.2
  rw [u]
  exact (mem_filter.mp m).2.2
end
end Relative.Packets
