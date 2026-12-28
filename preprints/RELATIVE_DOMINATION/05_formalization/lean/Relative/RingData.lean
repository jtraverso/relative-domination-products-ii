import Relative.GuardSound
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}
structure Rim (F : Frame X) (x : X) : Prop where
  sat : Saturated F
  single : F.1 x = {x}

def cycleMatrix (chord : Bool) : M 8 := fun i j =>
  Eight.graph 0 i j || (ShapeTree.edge 2 3 i j && chord)

theorem plain : cycleMatrix false = Eight.graph 0 := by
  funext i j
  simp [cycleMatrix]

def lowIndex (i : I) := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6
def blockedAt (F : Frame X) {x : X} (e : I ≃ outside x) (i : I) :=
  ∀ s ∈ F.2, ¬ ∀ j, lowIndex j → j ≠ i → (e j).val ∈ s

theorem blockFrom (h : Rim F x) (e : I ≃ outside x) (t : Bool)
    (eq : ShapeTree.entries F e = cycleMatrix t)
    (i j z : I) (p : ∀ v, (lowIndex v ∧ v ≠ i) ∨ cycleMatrix t j v = true ∨ v = z)
    (a : ({x,(e z).val} : Finset X) ∈ F.2) : blockedAt F e i := by
  intro s m w
  have b := h.sat.1.2.2.2 {s,F.1 (e j).val,{x,(e z).val}}
    (insert_subset m (insert_subset (h.sat.1.2.2.1 _) (singleton_subset_iff.mpr a))) (by
      intro y _
      by_cases n : y = x
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),mem_insert.mpr (.inl n)⟩
      obtain ⟨v,rfl⟩ := allRows e y (mem_erase.mpr ⟨n,mem_univ _⟩)
      rcases p v with ⟨d,u⟩|d|rfl
      · exact ⟨_,mem_insert_self ..,w v d u⟩
      · rw [← eq,ShapeTree.entries,decide_eq_true_eq] at d
        exact ⟨_,mem_insert_of_mem (mem_insert_self ..),d⟩
      exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
        mem_insert_of_mem (mem_singleton_self _)⟩)
  exact absurd (b.trans card_le_three) (by decide)

structure Wheel (F : Frame X) (x : X) where
  h : Rim F x
  e : I ≃ outside x
  chord : Bool
  eq : ShapeTree.entries F e = cycleMatrix chord
  gap : ∀ i : I, i = 2 ∨ i = 6 → blockedAt F e i

namespace Wheel
omit [Fintype X] in
theorem away (h : Rim F x) {y z} (d : y ≠ x) (a : z ∈ F.1 y) : z ≠ x := by
  rintro rfl
  have q := h.sat.1.2.1 _ _ a
  rw [h.single,mem_singleton] at q
  exact d q

def tag : Label := Eight.v 0 0 1 2 1 2 1 2
variable (p : Wheel F x)
def r (i : I) := (p.e i).val
def c := tint p.e tag
theorem atRow (i) : p.c (p.r i) = tag i := tintAt _ _ _
theorem atX : p.c x = 3 := tintX _ _
theorem ne (i) : p.r i ≠ x := (mem_erase.mp (p.e i).property).1
theorem inj : Function.Injective p.r :=
  fun _ _ e => p.e.injective (Subtype.ext e)
theorem index {y} (d : y ≠ x) : ∃ j, p.r j = y :=
  allRows p.e _ (mem_erase.mpr ⟨d,mem_univ _⟩)
theorem mat (i j) : p.r j ∈ F.1 (p.r i) ↔ cycleMatrix p.chord i j = true := by
  rw [← p.eq,ShapeTree.entries,decide_eq_true_eq]; rfl

theorem singleColor (y) (b : p.c y = 3) : y = x := by
  by_contra n
  obtain ⟨i,rfl⟩ := p.index n
  rw [atRow] at b
  exact (show ∀ i, tag i ≠ 3 by decide) i b

def center : C → I := fun k => if k = 0 then 0 else if k = 1 then 4 else 5

theorem facts : ∀ t : Bool,
    (∀ k, k ≠ 3 → tag (center k) = k ∧
      (∀ i, tag i = k → cycleMatrix t (center k) i = true) ∧
      (k ≠ 0 → ∀ i, cycleMatrix t (center k) i = true → tag i = k)) ∧
    (∀ i, tag i = 0 → ∀ j, tag j = 0 → cycleMatrix t i j = true) ∧
    (∀ i, tag i = 0 ∨ tag i = 1 → cycleMatrix t i 5 = true ∨
      cycleMatrix t i 7 = true → i = 6) ∧
    (∀ i, cycleMatrix t 1 i = true ∨ cycleMatrix t 4 i = true ∨ i = 5 ∨ i = 7) ∧
    (∀ i, tag i = 0 ∨ tag i = 1 ∨ cycleMatrix t 5 i = true) ∧
    (∀ i, tag i = 0 ∨ tag i = 1 ∨ cycleMatrix t 7 i = true ∨ i = 3) := by
  decide +kernel

theorem full (k : C) (a : k ≠ 3) : Full p.c k (F.1 (p.r (center k))) := by
  intro y g
  have d : y ≠ x := by rintro rfl; exact a (g.symm.trans p.atX)
  obtain ⟨i,rfl⟩ := p.index d
  rw [atRow] at g
  exact (p.mat _ _).mpr (((facts p.chord).1 k a).2.1 _ g)

theorem supply (k) : ∃ s ∈ F.2, Full p.c k s := by
  by_cases n : k = 3
  · subst k
    exact ⟨_,p.h.sat.1.2.2.1 x,fun y a => (p.singleColor y a).symm ▸ p.h.sat.1.1 x⟩
  exact ⟨_,p.h.sat.1.2.2.1 _,p.full k n⟩

theorem anchor (k) : (∃ i, p.c i = k ∧ inside F p.c i ∧ Full p.c k (F.1 i)) ∨
    (∀ i, p.c i = k → Full p.c k (F.1 i)) := by
  by_cases a : k = 3
  · subst k
    right
    intro i b y g
    rw [p.singleColor i b,p.singleColor y g]
    exact p.h.sat.1.1 _
  have row {y} (g : p.c y = k) : ∃ i, p.r i = y := p.index (by
    rintro rfl;exact a (g.symm.trans p.atX))
  by_cases b : k = 0
  · right
    intro i s j t
    obtain ⟨i,rfl⟩ := row s
    obtain ⟨j,rfl⟩ := row t
    rw [atRow] at s t
    exact (p.mat _ _).mpr ((facts p.chord).2.1 i (s.trans b) j (t.trans b))
  left
  have u := (facts p.chord).1 k a
  refine ⟨_,(p.atRow _).trans u.1,?_,p.full k a⟩
  intro y g
  obtain ⟨i,rfl⟩ := p.index (away p.h (p.ne _) g)
  rw [atRow,atRow,u.1]
  exact u.2.2 b i ((p.mat _ _).mp g)

theorem lostPair {y} (ab : p.c y = 0 ∨ p.c y = 1)
    (loss : ¬ Full p.c (p.c y) (F.1 y)) : ∃ i, (i = 2 ∨ i = 6) ∧ p.r i = y := by
  have d : y ≠ x := by rintro rfl;rw [p.atX] at ab;exact absurd ab (by decide)
  obtain ⟨i,rfl⟩ := p.index d
  rw [atRow] at ab loss
  have t : ∀ j : I, tag j = 0 ∨ tag j = 1 →
      (j = 2 ∨ j = 6) ∨ ∀ k, tag k = tag j → cycleMatrix p.chord j k = true := by
    cases p.chord <;> decide +kernel
  rcases t i ab with a|a
  · exact ⟨i,a,rfl⟩
  apply (loss ?_).elim
  intro z g
  have ne : z ≠ x := by
    rintro rfl
    rw [p.atX] at g
    rw [← g] at ab
    exact absurd ab (by decide)
  obtain ⟨k,rfl⟩ := p.index ne
  rw [atRow] at g
  exact (p.mat i k).mpr (a k g)

theorem noRed {s} (a : s ∈ F.2) (b : x ∈ s) (d : p.r 5 ∈ s) (f : p.r 7 ∈ s) : False := by
  have l := p.h.sat.1.2.2.1
  have q := p.h.sat.1.2.2.2 {s,F.1 (p.r 1),F.1 (p.r 4)}
    (insert_subset a (insert_subset (l _) (singleton_subset_iff.mpr (l _)))) (by
      intro y _
      by_cases m : y = x
      · exact ⟨_,mem_insert_self ..,m.symm ▸ b⟩
      obtain ⟨i,rfl⟩ := p.index m
      rcases (facts p.chord).2.2.2.1 i with t|t|rfl|rfl
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),(p.mat _ _).mpr t⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),(p.mat _ _).mpr t⟩
      · exact ⟨_,mem_insert_self ..,d⟩
      exact ⟨_,mem_insert_self ..,f⟩)
  exact absurd (q.trans card_le_three) (by decide)
end Wheel
end
end Relative.Packets
