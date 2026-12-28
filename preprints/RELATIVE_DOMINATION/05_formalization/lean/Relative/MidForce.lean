import Relative.MidSound
import Relative.MidRank
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

structure Position (F : Frame X) (x : X) (k : Idx) where
  h : Saturated F
  iso : F.1 x = {x}
  e : I ≃ outside x
  eq : ShapeTree.entries F e = matrix k
  size : 2 ≤ (K F x).card
  pair : ∀ y ∈ T F x, ∀ z ∈ T F x, ({y,z} : Finset X) ∈ F.2

namespace Position
variable {k : Idx} (p : Position F x k)
def r (i : I) := (p.e i).val
def blue (i) := p.r i ∈ T F x
def key (i) := p.r i ∈ K F x

theorem mat (i j : I) : p.r j ∈ F.1 (p.r i) ↔ matrix k i j = true := by
  rw [← p.eq,ShapeTree.entries,decide_eq_true_eq]; rfl

theorem index {y} (m : y ∈ K F x) : ∃ i, p.r i = y :=
  allRows p.e y (mem_erase.mpr ⟨(mem_filter.mp m).2.1,mem_univ _⟩)

theorem disj {i} (a : p.blue i) (b : p.key i) : False :=
  (mem_filter.mp a).2.2 b

theorem another (i) : ∃ j, p.key j ∧ j ≠ i := by
  by_contra! n
  have t : K F x ⊆ {p.r i} := by
    intro y m
    obtain ⟨j,rfl⟩ := p.index m
    exact mem_singleton.mpr (congrArg _ (n j m))
  exact absurd (p.size.trans ((card_le_card t).trans (card_singleton _).le)) (by decide)

theorem omitted (i) {s t : Finset X} (a : s ∈ F.2) (b : t ∈ F.2)
    (f : ∀ j, p.r j ∈ s ∨ p.r j ∈ t ∨ j = i) : p.blue i := by
  refine mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (p.e i).property).1,?_⟩
  intro z
  have l := (mem_filter.mp z).2.2
  have q := pairs p.h.1 a b _ (singleton_subset_iff.mpr l) (by
    intro y h
    refine ⟨_,mem_singleton_self _,?_⟩
    by_cases d : y = x
    · exact mem_insert.mpr (.inl d)
    obtain ⟨j,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    rcases f j with u|u|rfl
    · exact (h (mem_union_left _ u)).elim
    · exact (h (mem_union_right _ u)).elim
    exact mem_insert_of_mem (mem_singleton_self _))
  rw [card_singleton] at q
  contradiction

theorem fromRows (i a b : I)
    (f : ∀ j, matrix k a j = true ∨ matrix k b j = true ∨ j = i) : p.blue i := by
  apply p.omitted i (p.h.1.2.2.1 (p.r a)) (p.h.1.2.2.1 (p.r b))
  intro j
  rw [p.mat,p.mat]
  exact f j

theorem fromPair (i a : I) {b c : I} (u : p.blue b) (v : p.blue c)
    (f : ∀ j, matrix k a j = true ∨ j = b ∨ j = c ∨ j = i) : p.blue i := by
  apply p.omitted i (p.h.1.2.2.1 (p.r a)) (p.pair _ u _ v)
  intro j
  rcases f j with w|rfl|rfl|w
  · exact .inl ((p.mat _ _).mpr w)
  · exact .inr (.inl (mem_insert_self ..))
  · exact .inr (.inl (mem_insert_of_mem (mem_singleton_self _)))
  exact .inr (.inr w)

def add (i j : I) := insert (p.r j) (F.1 (p.r i)) ∈ F.2

theorem enlarge (i j a : I) {b} (v : p.key b)
    (g : ∀ t, p.key t → t ≠ b → matrix k a t = true)
    (w : ∀ t, t = j ∨ matrix k i t = true → matrix k a t = true ∨ t = b) :
    p.add i j := by
  have l : K F x \ F.1 (p.r a) ⊆ {p.r b} := by
    intro y m
    obtain ⟨d,f⟩ := mem_sdiff.mp m
    obtain ⟨t,rfl⟩ := p.index d
    by_cases z : t = b
    · exact mem_singleton.mpr (congrArg _ z)
    exact (f ((p.mat _ _).mpr (g t d z))).elim
  have away (i) : x ∉ F.1 (p.r i) := by
    intro u
    have z := p.h.1.2.1 _ _ u
    rw [p.iso,mem_singleton] at z
    exact (mem_erase.mp (p.e i).property).1 z
  apply down p.h (fillCritical p.h (p.h.1.2.2.1 _) (away a)
    ((card_le_card l).trans (card_singleton _).le))
  intro y m
  have d : y ≠ x := by
    rintro rfl
    rcases mem_insert.mp m with u|u
    · exact (mem_erase.mp (p.e j).property).1 u.symm
    exact away i u
  obtain ⟨t,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨d,mem_univ _⟩)
  have u : t = j ∨ matrix k i t = true :=
    (mem_insert.mp m).imp (fun e => p.e.injective (Subtype.ext e)) (p.mat _ _).mp
  rcases w t u with z|rfl
  · exact mem_union_left _ ((p.mat _ _).mpr z)
  exact mem_union_right _ v

theorem direct (i j a : I)
    (w : ∀ t, t = j ∨ matrix k i t = true → matrix k a t = true) :
    p.add i j := by
  apply down p.h (p.h.1.2.2.1 (p.r a))
  apply insert_subset ((p.mat a j).mpr (w j (.inl rfl)))
  intro y m
  have d : y ≠ x := by
    rintro rfl
    have z := p.h.1.2.1 _ _ m
    rw [p.iso,mem_singleton] at z
    exact (mem_erase.mp (p.e i).property).1 z
  obtain ⟨t,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨d,mem_univ _⟩)
  exact (p.mat a t).mpr (w t (.inr ((p.mat i t).mp m)))

theorem mismatch (i j : I) (n : matrix k i j = false) (u : p.add i j) (v : p.add j i) :
    False := by
  have e := (p.mat i j).mp (Saturation.edge p.h _ _ u v)
  simp [n] at e
end Position
end
end Relative.Packets.Middle
