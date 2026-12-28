import Relative.ShelterBound
import Relative.TwinCases
namespace Relative.Packets.Middle
open Finset Saturation ShapeTree Absorb
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096

namespace Position
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}
variable (p : Position F x 80)


def finalColor := tags 3 (Eight.v 0 0 2 2 1 2 2 1)
theorem lastCost (S : Finset X) (sm : S.card ≤ 2) (miss : x ∉ S) :
    (S.image (p.color finalColor) ∪ colors (p.color finalColor) (S.image F.1)).card ≤ S.card ∨
      unusual F (p.color finalColor) (p.v (some 2)) (p.v (some 3)) S := by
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

  have rule : ∀ s ∈ allI.sublists, s.length ≤ 2 →
      (price 80 finalColor s).length ≤ s.length ∨
      (s.length = 2 ∧ (∃ i ∈ s, finalColor (some i) = 2) ∧
        (∃ j ∈ s, finalColor (some j) = 1) ∧ (∀ i ∈ s, finalColor (some i) ≠ 0) ∧
        2 ∉ s ∧ 3 ∉ s ∧ ∃ y, finalColor y = 2 ∧ ∀ i ∈ s, contact 80 (some i) y = false) := by
    decide +kernel
  rcases rule s (List.mem_sublists.mpr List.filter_sublist) (bound.trans sm) with
    f|⟨l,⟨i,r,h⟩,⟨j,t,u⟩,zero,na,nb,y,d,g⟩
  swap
  · right
    refine ⟨by omega,mem_image.mpr ⟨_,(mem i).mp r,(p.atV _ _).trans h⟩,
      mem_image.mpr ⟨_,(mem j).mp t,(p.atV _ _).trans u⟩,?_,
      fun w => na ((mem 2).mpr w),fun w => nb ((mem 3).mpr w),p.v y,(p.atV _ _).trans d,?_⟩
    · intro q
      obtain ⟨w,e,m⟩ := mem_image.mp q
      obtain ⟨k,a,rfl⟩ := row w e
      exact zero k a ((p.atV _ _).symm.trans m)
    intro w e
    obtain ⟨k,a,rfl⟩ := row w e
    rw [p.adj,g k a];decide
  left
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro i g
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 i,decide_eq_true ?_⟩
  rcases mem_union.mp g with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(p.atV finalColor _).symm⟩
  right
  intro j v
  obtain ⟨w,r,d⟩ := (mem_filter.mp t).2 _ ((p.atV finalColor j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,(p.adj _ _).mp d⟩


theorem lastBound (m : p.has [some 2,some 3,some 5,some 6])
    (red : p.has [some 0,none]) : (sys F p.h.1).Bound 4 := by
  have t := p.physical [some 0,some 4,some 7] (some 4) (by decide +kernel)
  have f := p.physical [some 0,some 1,some 5,some 6] (some 1) (by decide +kernel)
  have u := p.triple _ _ [some 1,none] (by decide) m t
  have w := p.triple [some 0,some 1,some 2,some 3,some 4] _ [some 7,none] (by decide)
    (p.physical _ (some 0) (by decide +kernel)) f
  have n := p.triple _ _ [some 1,some 4,some 7] (by decide) m red
  have d := p.triple _ _ [some 2,some 3,none] (by decide) f t
  have lift (k) (z) (l : p.has z) (h : ∀ i, finalColor i = k → i ∈ z) :
      ∃ s ∈ F.2, Full (p.color finalColor) k s := by
    obtain ⟨s,b,f⟩ := l
    refine ⟨s,b,?_⟩
    intro y g
    obtain ⟨i,rfl⟩ := p.all y
    rw [p.atV] at g
    exact f i (h i g)

  refine Shelter.bound (F:=F) (x:=x)
    ⟨p.h.1,p.iso,p.color finalColor,?_,?_,?_,p.v (some 2),p.v (some 3),?_,?_,
      p.v (some 1),p.v (some 7),⟨p.atV finalColor _,p.atV finalColor _⟩,?_,?_,?_,?_,?_,p.lastCost⟩
  · have h : ∀ i, finalColor i = 3 ↔ i = none := by decide +kernel
    intro i
    constructor
    · obtain ⟨j,rfl⟩ := p.all i
      rw [p.atV,h]
      rintro rfl;rfl
    rintro rfl
    exact p.atX _
  · intro k
    rcases (show ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) k with rfl|rfl|rfl|rfl
    · exact ⟨_,p.h.1.2.2.1 _,p.fillClass finalColor 0 (some 0) (by decide +kernel)⟩
    · exact ⟨_,p.h.1.2.2.1 _,p.fillClass finalColor 1 (some 7) (by decide +kernel)⟩
    · exact lift _ _ m (by decide +kernel)
    exact ⟨_,p.h.1.2.2.1 _,p.fillClass finalColor 3 none (by decide +kernel)⟩
  · have h : ∀ i, low (finalColor i) → ∀ j, finalColor j = finalColor i → contact 80 i j = true := by
      unfold low;decide +kernel
    intro i l
    obtain ⟨j,rfl⟩ := p.all i
    rw [p.atV] at l ⊢
    exact p.fillClass finalColor _ _ (h j l)

  · exact ⟨fun e => (by decide : (2 : I) ≠ 3) (p.e.injective (Subtype.ext e)),
      p.atV finalColor _,p.atV finalColor _⟩
  · intro s a b l r
    exact d ⟨s,a,by simp [l,r,show p.v none ∈ s from b]⟩
  · intro s a b
    exact ⟨fun l => u ⟨s,a,by simp [l,show p.v none ∈ s from b]⟩,
      fun l => w ⟨s,a,by simp [l,show p.v none ∈ s from b]⟩⟩
  · intro s a b l
    have j := l _ (show p.color finalColor (p.v (some 4)) = 1 from p.atV finalColor _)
    have k := l _ (show p.color finalColor (p.v (some 7)) = 1 from p.atV finalColor _)
    exact n ⟨s,a,by simp [b,j,k]⟩
  · intro i z
    obtain ⟨j,rfl⟩ := p.all i
    rw [p.atV] at z
    have h : ∀ j, finalColor j = 0 → j = some 0 ∨ j = some 1 := by decide +kernel
    rcases h j z with rfl|rfl
    · exact ⟨p.v (some 5),p.v (some 6),fun e => (by decide : (5 : I) ≠ 6)
        (p.e.injective (Subtype.ext e)),p.atV finalColor _,p.atV finalColor _,
        by rw [p.adj];decide +kernel,by rw [p.adj];decide +kernel⟩
    exact ⟨p.v (some 2),p.v (some 3),fun e => (by decide : (2 : I) ≠ 3)
      (p.e.injective (Subtype.ext e)),p.atV finalColor _,p.atV finalColor _,
      by rw [p.adj];decide +kernel,by rw [p.adj];decide +kernel⟩
  · have h : ∀ i, i = some 2 ∨ i = some 3 → contact 80 i (some 1) = false ∧
        ∀ j, finalColor j = 1 → contact 80 i j = false := by decide +kernel
    have liftFar (i) (a : i = some 2 ∨ i = some 3) : p.v (some 1) ∉ F.1 (p.v i) ∧
        ∀ y, p.color finalColor y = 1 → y ∉ F.1 (p.v i) := by
      refine ⟨by rw [p.adj,(h _ a).1];decide,?_⟩
      intro y b
      obtain ⟨j,rfl⟩ := p.all y
      rw [p.atV] at b
      rw [p.adj,(h _ a).2 _ b];decide
    rintro _ (rfl|rfl)
    · exact liftFar _ (.inl rfl)
    exact liftFar _ (.inr rfl)
  intro i t
  obtain ⟨j,rfl⟩ := p.all i
  have h : ∀ j, contact 80 j (some 7) = true →
      finalColor j = 1 ∧ contact 80 j (some 1) = false := by decide +kernel
  obtain ⟨g,l⟩ := h _ ((p.adj _ _).mp t)
  exact ⟨(p.atV _ _).trans g,by rw [p.adj,l];decide⟩

theorem otherRed :
    p.has [some 0,none] ∨ p.has [some 1,none] ∨ p.has [some 2,none] ∨ p.has [some 3,none] ∨
    p.has [some 5,none] ∨ p.has [some 6,none] ∨ p.has [some 7,none] := by
  obtain ⟨i,a,n⟩ := p.another 4
  have f : p.has [some i,none] := by_contra fun h => p.disj (p.tailOfMissing i h) a
  have alt : ∀ i : I, i ≠ 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  rcases alt _ n with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [f]

end
end Position
end Relative.Packets.Middle
