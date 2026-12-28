import Relative.HeavyBound
namespace Relative.Packets.Middle
open Finset Saturation ShapeTree Absorb
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096

namespace Position
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}
variable (p : Position F x 170)

def crown := tags 3 (Eight.v 0 3 3 1 0 2 2 1)
theorem crownCost (S : Finset X) (sm : S.card ≤ 2) (miss : x ∉ S) :
    (S.image (p.color crown) ∪ colors (p.color crown) (S.image F.1)).card ≤ S.card := by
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
  have rule : ∀ l ∈ allI.sublists, l.length ≤ 2 → (price 170 crown l).length ≤ l.length :=
    by decide +kernel
  have f := rule s (List.mem_sublists.mpr List.filter_sublist) (bound.trans sm)
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro i g
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 i,decide_eq_true ?_⟩
  rcases mem_union.mp g with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(p.atV crown _).symm⟩
  right
  intro j v
  obtain ⟨w,r,d⟩ := (mem_filter.mp t).2 _ ((p.atV crown j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,(p.adj _ _).mp d⟩

theorem crownBound (m : p.has [some 5,some 6]) (d : p.has [some 1,some 2,none])
    (n : ¬ p.has [some 0,some 3,some 4,some 7]) (u : ¬ p.has [some 4,none])
    (w : ¬ p.has [some 7,none]) : (sys F p.h.1).Bound 4 := by
  let t : C → J := fun j => if j = 0 then some 4 else some 7
  have lift (k) (z) (l : p.has z) (h : ∀ i, crown i = k → i ∈ z) :
      ∃ s ∈ F.2, Full (p.color crown) k s := by
    obtain ⟨s,b,f⟩ := l
    refine ⟨s,b,?_⟩
    intro y g
    obtain ⟨i,rfl⟩ := p.all y
    rw [p.atV] at g
    exact f i (h i g)
  refine Heavy.bound (F:=F) (x:=x)
    ⟨p.h.1,p.iso,p.color crown,p.atX crown,?_,?_,fun k => p.v (t k),?_,?_,?_,?_,
      p.v (some 5),p.v (some 6),?_,p.crownCost⟩
  · intro k
    rcases (show ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) k with rfl|rfl|rfl|rfl
    · exact ⟨_,p.h.1.2.2.1 _,p.fillClass crown 0 (some 4) (by decide +kernel)⟩
    · exact ⟨_,p.h.1.2.2.1 _,p.fillClass crown 1 (some 7) (by decide +kernel)⟩
    · exact lift _ _ m (by decide +kernel)
    exact lift _ _ d (by decide +kernel)
  · have h : ∀ i, low (crown i) → ∀ j, crown j = crown i → contact 170 i j = true := by
      unfold low;decide +kernel
    intro i l
    obtain ⟨j,rfl⟩ := p.all i
    rw [p.atV] at l ⊢
    exact p.fillClass crown _ _ (h j l)
  · intro k h
    refine ⟨(p.atV crown _).trans ?_,(p.innerRow crown _).mpr ?_⟩
    · rcases h with rfl|rfl <;> rfl
    rcases h with rfl|rfl <;> unfold t <;> decide +kernel
  · intro s a b k l h
    rcases l with rfl|rfl
    · exact u ⟨s,a,by simp [show p.v (some 4) ∈ s from h,show p.v none ∈ s from b]⟩
    exact w ⟨s,a,by simp [show p.v (some 7) ∈ s from h,show p.v none ∈ s from b]⟩
  · intro s a b
    refine n ⟨s,a,?_⟩
    intro i l
    apply b
    rw [p.atV]
    exact (show ∀ j ∈ [some 0,some 3,some 4,some 7], low (crown j) by unfold low;decide) i l
  · have h : ∀ i, crown i = 2 → ∀ j, low (crown j) → contact 170 i j = false := by
      unfold low;decide +kernel
    intro i a j b
    obtain ⟨u,rfl⟩ := p.all i
    obtain ⟨v,rfl⟩ := p.all j
    rw [p.atV] at a b
    rw [p.adj,h u a v b];decide
  exact ⟨fun e => (by decide : (5 : I) ≠ 6) (p.e.injective (Subtype.ext e)),
    p.atV crown _,p.atV crown _⟩
end
end Position
end Relative.Packets.Middle
