import Relative.MidTest
namespace Relative.Packets.Middle.Position
open Finset ShapeTree Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}
variable {k : Idx} {allow : I → Bool} (p : Position F x k) (c : J → C)
def v : J → X := fun y => Option.elim y x (fun i => (p.e i).val)
def color (y : X) := if h : y ∈ outside x then c (some (p.e.symm ⟨y,h⟩)) else c none

theorem all (y) : ∃ j, p.v j = y := by
  by_cases d : y = x
  · exact ⟨none,d.symm⟩
  obtain ⟨i,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨d,mem_univ _⟩)
  exact ⟨some i,rfl⟩

theorem atV (i) : p.color c (p.v i) = c i := by
  cases i with
  | none => simp [color,v,outside]
  | some i => simp [color,v,(p.e i).property]

theorem atX : p.color c x = c none := p.atV c none

theorem adj (i j) : p.v j ∈ F.1 (p.v i) ↔ contact k i j = true := by
  have miss (t) : (p.e t).val ∉ F.1 x := by
    rw [p.iso,mem_singleton]
    exact (mem_erase.mp (p.e t).property).1
  cases i with
  | none =>
    cases j with
    | none => exact iff_of_true (p.h.1.1 _) rfl
    | some j => exact iff_of_false (miss j) (by change false ≠ true;decide)
  | some i =>
    cases j with
    | none => exact iff_of_false (fun g => miss i (p.h.1.2.1 _ _ g)) (by change false ≠ true;decide)
    | some j =>
      rw [contact,← p.eq,ShapeTree.entries,decide_eq_true_eq]
      rfl

theorem pure (z : J) (q : localTest k allow c z) (S : Finset X) (sm : S.card ≤ 2) (miss : x ∉ S)
    (good : ¬ criticalPair F (p.color c) S) :
    (S.image (p.color c) ∪ colors (p.color c) (S.image F.1)).card ≤ S.card := by
  let s := allI.filter fun i => decide ((p.e i).val ∈ S)
  have mem (i) : i ∈ s ↔ p.v (some i) ∈ S := by
    change i ∈ s ↔ (p.e i).val ∈ S
    simp [s,lists.1 i]
  have row (y) (r : y ∈ S) : ∃ i ∈ s, p.v (some i) = y := by
    have d : y ≠ x := by rintro rfl;exact miss r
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
  have f : (price k c s).length ≤ s.length := by
    rcases q.2.2.2.2.1 s (List.mem_sublists.mpr List.filter_sublist) (bound.trans sm) with
      l|⟨l,⟨i,r,t⟩,d,⟨j,h,u⟩⟩
    · exact l
    have n (y) (m : y ∈ S) : p.v j ∉ F.1 y := by
      obtain ⟨w,e,rfl⟩ := row y m
      rw [p.adj,u w e];decide
    exact (good ⟨by omega,⟨_,(mem i).mp r,(p.atV c _).trans t⟩,
      fun y m => ⟨by
        obtain ⟨w,e,rfl⟩ := row y m
        rw [p.atV];exact d w e,fun _ g => n y m (g _ ((p.atV c j).trans h))⟩,
      ⟨_,(p.atV c j).trans h,n⟩⟩).elim
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro i g
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 i,decide_eq_true ?_⟩
  rcases mem_union.mp g with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(p.atV c _).symm⟩
  right
  intro j v
  obtain ⟨w,r,d⟩ := (mem_filter.mp t).2 _ ((p.atV c j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,(p.adj _ _).mp d⟩
end
end Relative.Packets.Middle.Position
