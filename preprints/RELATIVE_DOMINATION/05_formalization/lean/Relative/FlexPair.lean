import Relative.FlexNear
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace ReserveKit.Choice
open Wheel
variable {p : ReserveKit F x} {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)


theorem shortage {s : Finset X} (l : s ∈ F.2)
    (f : ∃ t ∈ F.2, Full p.c 3 t ∧ ∀ y, low (p.c y) → y ∈ s ∨ y ∈ t) : False := by
  obtain ⟨t,a,b,c⟩ := f
  obtain ⟨z,d,e⟩ := p.supply 2
  have q := p.h.2.2.2 {s,t,z}
    (insert_subset l (insert_subset a (singleton_subset_iff.mpr d))) (by
      intro y _
      have v : low (p.c y) ∨ p.c y = 2 ∨ p.c y = 3 :=
        (show ∀ k : C, low k ∨ k = 2 ∨ k = 3 by unfold low;decide) _
      rcases v with u|u|u
      · rcases c y u with g|g
        · exact ⟨_,mem_insert_self ..,g⟩
        exact ⟨_,mem_insert_of_mem (mem_insert_self ..),g⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),e y u⟩
      exact ⟨_,mem_insert_of_mem (mem_insert_self ..),b y u⟩)
  exact absurd (q.trans card_le_three) (by decide)

theorem noLow {s : Finset X} (l : s ∈ F.2) (a : ∀ y, low (p.c y) → y ∈ s) : False := by
  obtain ⟨t,b,d⟩ := p.supply 3
  exact shortage (p := p) l ⟨t,b,d,fun y f => .inl (a y f)⟩

theorem notThree (cost : w D v = 2) (g : ext D v)
    (all : ∀ y, low (p.c y) → horizontal F D v y)
    {i} (f : p.watch i) (l : i ∈ D.A v) : False := by
  have a := card_pos.mpr g
  have b := card_pos.mpr (show (D.A v).Nonempty from ⟨_,l⟩)
  unfold w at cost
  obtain ⟨s,e⟩ := card_eq_one.mp (show (D.B v).card = 1 by omega)
  have served (y) (d : low (p.c y)) : s ∈ F.2 ∧ y ∈ s := by
    apply exteriorOnly (all y d) _ e
    intro j q t
    have z := card_le_one.mp (show (D.A v).card ≤ 1 by omega) j q i l
    subst j
    exact (p.separate y d).2 i f (p.h.2.1 _ _ t)
  by_cases m : ∃ y, low (p.c y)
  · obtain ⟨y,t⟩ := m
    exact noLow (p := p) (served y t).1 (fun j r => (served j r).2)
  exact noLow (p := p) (p.h.2.2.1 x) (fun y d => (m ⟨y,d⟩).elim)

include m in
theorem leafWhole (b : P.leaf v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (n : ¬ P.near v) : P.need v ⊆ whole F p.c D v := by
  intro k d
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y f
  by_contra t
  obtain ⟨z,r,g,_⟩ := (P.rescue m b.1 d f t).resolve_right (fun i => n i.1)
  have h := P.unique m b e a z r g.1
  subst z
  exact absurd (g.2.1.symm.trans l) (by decide)

include m in
theorem unitShort (b : P.leaf v) (e : D.J.Adj v u) (a : ext D u) (l : w D u = 1)
    (only : ∀ t, D.J.Adj u t → P.leaf t → t = v)
    (either : ∀ k, k ∈ P.need v ∨ k ∈ P.need u)
    (both : ∀ k, k = 0 ∨ k = 1 → k ∈ P.need u) : False := by
  have c := card_pos.mpr a
  have d := card_pos.mpr b.1
  have r := b.2.1
  unfold w at l r
  obtain ⟨s,z⟩ := card_eq_one.mp (show (D.B u).card = 1 by omega)
  have zero := card_eq_zero.mp (show (D.A u).card = 0 by omega)
  obtain ⟨t,lib,_⟩ := (Stock.replace m u (D.B u) Subset.rfl a ∅ (by simp)).2
  obtain ⟨j,f,o⟩ := lib
  rw [z,mem_singleton] at f
  subst j
  have away : ¬ P.near u := fun q =>
    (show (0 : C) ∉ ({2,3} : Finset C) by decide) (P.restrict q (both 0 (.inl rfl)))
  have served (y) (f : p.c y ∈ P.need u) (n : y ∉ s) : y ∈ D.A v := by
    have miss : ¬ horizontal F D u y :=
      fun q => n (exteriorOnly q (by simp [zero]) z).2
    obtain ⟨j,t,g,w⟩ := (P.rescue m a f rfl miss).resolve_right (fun q => away q.1)
    exact only j t g ▸ w
  by_cases all : ∀ y, low (p.c y) → y ∈ s
  · exact noLow (p := p) o.1 all
  push Not at all
  obtain ⟨y,t,gap⟩ := all
  have i := served y (both _ t) gap
  have few : (D.A v).card ≤ 1 := by omega
  have lowOnly (j) (k : j ∈ D.A v) : low (p.c j) := by
    rw [card_le_one.mp few _ k _ i]
    exact t
  have top (k : C) (g : k = 2 ∨ k = 3) : k ∈ P.need v := by
    by_contra h
    have n := (either k).resolve_left h
    obtain ⟨j,q⟩ : ∃ j : C, ∀ i : C, low i ∨ i = k ∨ i = j := by
      rcases g with rfl|rfl <;> unfold low <;> decide
    obtain ⟨b',m',f⟩ := p.supply j
    have rank := p.h.2.2.2 {s,F.1 y,b'}
      (insert_subset o.1 (insert_subset (p.h.2.2.1 _) (singleton_subset_iff.mpr m'))) (by
        intro a' _
        by_cases l' : a' ∈ s
        · exact ⟨_,mem_insert_self ..,l'⟩
        by_cases d' : p.c a' = j
        · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),f _ d'⟩
        have need : p.c a' ∈ P.need u := by
          rcases q (p.c a') with a|a|a
          · exact both _ a
          · rw [a];exact n
          exact (d' a).elim
        have eq := card_le_one.mp few _ (served _ need l') _ i
        exact ⟨_,mem_insert_of_mem (mem_insert_self ..),eq.symm ▸ p.h.1 _⟩)
    exact absurd (rank.trans card_le_three) (by decide)
  have pos := card_pos.mpr (show (D.A v).Nonempty from ⟨_,i⟩)
  apply taboo (p := p) (D := D) (v := v) (by omega) lowOnly (P.needZ m (top 2 (.inl rfl)))
  intro j f
  by_contra miss
  rcases P.rescue m b.1 (top 3 (.inr rfl)) (p.watched j f) miss with ⟨a',e',g,_⟩|⟨_,imp⟩
  · have eq := P.unique m b e a a' e' g.1
    subst a'
    have cost := g.2.1
    unfold w at cost
    omega
  exact imp f

end ReserveKit.Choice
end
end Relative.Packets
