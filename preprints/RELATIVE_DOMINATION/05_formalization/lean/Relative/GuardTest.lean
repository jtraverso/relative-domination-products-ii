import Relative.GuardBound
import Relative.Eight
import Relative.TreeSound
namespace Relative.Packets
open Finset ShapeTree Saturation
abbrev I := Fin 8
abbrev Label := I → C
def allI : List I := [0,1,2,3,4,5,6,7]
def allC : List C := [0,1,2,3]

def flags (M : ShapeTree.M 8) (a : Label) (s : List I) : List C :=
  allC.filter fun k => decide ((∃ i ∈ s, a i = k) ∨
    (k ≠ 3 ∧ ∀ j, a j = k → ∃ i ∈ s, M i j = true))

def Test (M : ShapeTree.M 8) (a : Label) :=
  (∃ i, ∀ j, a j = 3 → j = i) ∧
  (∀ k, k ≠ 3 → (∃ i, ∀ j, a j = k → M i j = true) ∧
    ((∃ i, a i = k ∧ ∀ j, M i j = true → a j = k) ∨
    (∀ i, a i = k → ∀ j, a j = k → M i j = true))) ∧
  (∀ s ∈ allI.sublists, s.length < 4 → (flags M a s).length ≤ s.length)
instance (M : ShapeTree.M 8) (a : Label) : Decidable (Test M a) := by
  unfold Test
  infer_instance

theorem lists : (∀ i, i ∈ allI) ∧ allI.Nodup ∧ ∀ k, k ∈ allC := by decide +kernel

open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}
abbrev outside (x : X) := (univ.erase x : Finset X)
variable (e : I ≃ outside x) (a : Label)
def tint (y : X) := if t : y ∈ outside x then a (e.symm ⟨y,t⟩) else 3

theorem tintAt (i) : tint e a (e i).val = a i := by simp [tint,(e i).property]
theorem tintX : tint e a x = 3 := by simp [tint,outside]

theorem liftPure (l : F.1 x = {x}) (h : Valid F)
    (ok : Test (ShapeTree.entries F e) a) (S : Finset X) (small : S.card < 4)
    (active : ∀ i ∈ S, F.1 i ≠ {i}) :
    (S.image (tint e a) ∪ colors (tint e a) (S.image F.1)).card ≤ S.card := by
  let s := allI.filter fun i => decide ((e i).val ∈ S)
  have mem (i) : i ∈ s ↔ (e i).val ∈ S := by simp [s,lists.1 i]
  have row (y) (r : y ∈ S) : ∃ i ∈ s, (e i).val = y := by
    have d : y ≠ x := by rintro rfl; exact active _ r l
    obtain ⟨i,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    exact ⟨i,(mem i).mpr r,rfl⟩
  have bound : s.length ≤ S.card := by
    have eq : (s.toFinset.image (fun i => (e i).val)).card = s.length :=
      (card_image_of_injective _ (fun _ _ g => e.injective (Subtype.ext g))).trans
        (List.toFinset_card_of_nodup (List.Nodup.filter _ lists.2.1))
    exact eq.symm.le.trans (card_le_card (by
      intro y b
      obtain ⟨i,t,rfl⟩ := mem_image.mp b
      exact (mem i).mp (List.mem_toFinset.mp t)))
  have f := ok.2.2 s (List.mem_sublists.mpr List.filter_sublist) (bound.trans_lt small)
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro k b
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 k,decide_eq_true ?_⟩
  rcases mem_union.mp b with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(tintAt e a i).symm⟩
  have g := (mem_filter.mp t).2
  right
  constructor
  · rintro rfl
    obtain ⟨z,r,d⟩ := g x (tintX e a)
    obtain ⟨y,m,rfl⟩ := mem_image.mp r
    have ne := h.2.1 _ _ d
    rw [l,mem_singleton] at ne
    exact active y m (ne.symm ▸ l)
  intro j v
  obtain ⟨z,r,d⟩ := g _ ((tintAt e a j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,decide_eq_true d⟩

theorem liftTest (l : F.1 x = {x}) (h : Valid F)
    (red : ∀ i, a i = 3 → ({x,(e i).val} : Finset X) ∈ F.2)
    (ok : Test (ShapeTree.entries F e) a) : Pattern F (tint e a) := by
  have back (y) (k : C) (b : tint e a y = k) (n : k ≠ 3) :
      ∃ j, (e j).val = y ∧ a j = k := by
    have d : y ≠ x := by rintro rfl;exact n (b.symm.trans (tintX e a))
    obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    exact ⟨j,rfl,(tintAt e a j).symm.trans b⟩
  refine ⟨?_,?_,liftPure e a l h ok⟩
  · intro k
    by_cases n : k = 3
    · subst k
      obtain ⟨i,g⟩ := ok.1
      let s := if a i = 3 then ({x,(e i).val} : Finset X) else {x}
      have lib : s ∈ F.2 := by
        unfold s
        split
        · exact red _ (by assumption)
        rw [← l]
        exact h.2.2.1 x
      refine ⟨s,lib,?_⟩
      intro y b
      by_cases d : y = x
      · subst y; unfold s; split <;> simp
      obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
      rw [tintAt] at b
      have r := g j b
      subst j
      simp [s,b]
    obtain ⟨i,t⟩ := (ok.2.1 k n).1
    refine ⟨_,h.2.2.1 (e i).val,?_⟩
    intro y b
    obtain ⟨j,rfl,r⟩ := back y k b n
    exact of_decide_eq_true (t j r)
  intro k
  by_cases n : k = 3
  · subst k
    exact .inl ⟨x,tintX e a,fun y b => congrArg _ (mem_singleton.mp (l ▸ b))⟩
  rcases (ok.2.1 k n).2 with ⟨i,o,t⟩|t
  · refine .inl ⟨_,(tintAt e a i).trans o,?_⟩
    intro y b
    have d : y ≠ x := by
      rintro rfl
      have z := h.2.1 _ _ b
      rw [l,mem_singleton] at z
      exact (mem_erase.mp (e i).property).1 z
    obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    rw [tintAt,tintAt,o]
    exact t j (decide_eq_true b)
  right
  intro y b z q
  obtain ⟨i,rfl,r⟩ := back y k b n
  obtain ⟨j,rfl,s⟩ := back z k q n
  exact of_decide_eq_true (t i r j s)
end
end Relative.Packets
