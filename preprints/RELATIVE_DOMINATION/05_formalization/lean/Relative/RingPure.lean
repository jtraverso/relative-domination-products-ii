import Relative.RingData
namespace Relative.Packets.Wheel
open Finset Saturation ShapeTree Absorb

set_option maxRecDepth 8000 in
theorem pureTest : ∀ t : Bool, ∀ s ∈ allI.sublists, s.length < 4 → s ≠ [2,3] →
    (flags (cycleMatrix t) tag s).length ≤ s.length := by decide +kernel

open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} (p : Wheel F x)

theorem pureBill (S : Finset X) (small : S.card < 4) (active : ∀ i ∈ S, F.1 i ≠ {i})
    (diff : S ≠ {p.r 2,p.r 3}) :
    (S.image p.c ∪ colors p.c (S.image F.1)).card ≤ S.card := by
  let s := allI.filter fun i => decide ((p.e i).val ∈ S)
  have mem (i) : i ∈ s ↔ (p.e i).val ∈ S := by simp [s,lists.1 i]
  have row (y) (r : y ∈ S) : ∃ i ∈ s, (p.e i).val = y := by
    have d : y ≠ x := by rintro rfl; exact active _ r p.h.single
    obtain ⟨i,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    exact ⟨i,(mem i).mpr r,rfl⟩
  have bound : s.length ≤ S.card := by
    have eq : (s.toFinset.image (fun i => (p.e i).val)).card = s.length :=
      (card_image_of_injective _ (fun _ _ g => p.e.injective (Subtype.ext g))).trans
        (List.toFinset_card_of_nodup (List.Nodup.filter _ lists.2.1))
    exact eq.symm.le.trans (card_le_card (by
      intro y b
      obtain ⟨i,t,rfl⟩ := mem_image.mp b
      exact (mem i).mp (List.mem_toFinset.mp t)))
  have memS (i) : i ∈ s ↔ p.r i ∈ S := mem i
  have d : s ≠ [2,3] := by
    intro f
    apply diff
    ext y
    constructor
    · intro m
      obtain ⟨i,u,rfl⟩ := row y m
      rw [f] at u
      simp at u
      rcases u with rfl|rfl <;> simp [r]
    intro m
    rcases mem_insert.mp m with rfl|g
    · exact (memS 2).mp (by simp [f])
    rw [mem_singleton] at g
    rw [g]
    exact (memS 3).mp (by simp [f])
  have f := pureTest p.chord s (List.mem_sublists.mpr List.filter_sublist) (bound.trans_lt small) d
  rw [← p.eq] at f
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro k b
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 k,decide_eq_true ?_⟩
  rcases mem_union.mp b with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(p.atRow i).symm⟩
  have g := (mem_filter.mp t).2
  right
  constructor
  · rintro rfl
    obtain ⟨z,r,d⟩ := g x (p.atX)
    obtain ⟨y,m,rfl⟩ := mem_image.mp r
    have ne := p.h.sat.1.2.1 _ _ d
    rw [p.h.single,mem_singleton] at ne
    exact active y m (ne.symm ▸ p.h.single)
  intro j v
  obtain ⟨z,r,d⟩ := g _ ((p.atRow j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,decide_eq_true d⟩

end
end Relative.Packets.Wheel
