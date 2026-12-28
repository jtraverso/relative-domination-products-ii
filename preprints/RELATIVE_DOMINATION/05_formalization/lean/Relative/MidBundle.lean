import Relative.MidReserve
import Relative.MidShift
namespace Relative.Packets.Middle
open Saturation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem reserve11 (p : Position F x 11) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 1 2 1 2 2 2)) (by decide +kernel) (by decide)

theorem reserve23 (p : Position F x 23) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 0 1 2 0 1 2 2)) (by decide +kernel) (by decide)

theorem reserve26 (p : Position F x 26) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 1 2 1 2 2 2)) (by decide +kernel) (by decide)

theorem reserve28 (p : Position F x 28) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 2 0 1 0 1)) (by decide +kernel) (by decide)

theorem reserve32 (p : Position F x 32) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 2 0 1 1)) (by decide +kernel) (by decide)

theorem reserve33 (p : Position F x 33) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 0 1 1 2 2 2)) (by decide +kernel) (by decide)

theorem reserve35 (p : Position F x 35) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 0 1 2 0 1 2 2)) (by decide +kernel) (by decide)

theorem reserve41 (p : Position F x 41) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 0 2 1 1)) (by decide +kernel) (by decide)

theorem reserve47 (p : Position F x 47) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 0 1 1 2 2 2)) (by decide +kernel) (by decide)

theorem reserve50 (p : Position F x 50) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 1 2 2 1 2 1)) (by decide +kernel) (by decide)

theorem reserve82 (p : Position F x 82) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 1 0 2 0 1)) (by decide +kernel) (by decide)

theorem reserve84 (p : Position F x 84) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 0 1 2 1 2 2)) (by decide +kernel) (by decide)

theorem reserve86 (p : Position F x 86) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 0 1 2 1 2 2)) (by decide +kernel) (by decide)

theorem reserve97 (p : Position F x 97) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 1 0 2 1)) (by decide +kernel) (by decide)

theorem reserve106 (p : Position F x 106) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 1 2 0 1)) (by decide +kernel) (by decide)

theorem reserve112 (p : Position F x 112) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 2 0 1 1)) (by decide +kernel) (by decide)

theorem reserve123 (p : Position F x 123) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 1 0 1 2)) (by decide +kernel) (by decide)

theorem reserve125 (p : Position F x 125) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 2 0 1 0 1 2)) (by decide +kernel) (by decide)

theorem reserve146 (p : Position F x 146) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 2 2 1 2 0 2 0 1)) (by decide +kernel) (by decide)

theorem reserve147 (p : Position F x 147) : (sys F p.h.1).Bound 4 := by
  exact p.directBound (tags 3 (Eight.v 0 0 2 0 1 1 2 2)) (by decide +kernel) (by decide)

theorem reserve16 (p : Position F x 16) : (sys F p.h.1).Bound 4 := by
  have t3 := p.fromRows 3 1 6 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t6 := p.fromRows 6 3 4 (by decide +kernel)
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact (p.disj t3 v).elim
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  have f04 := p.incompatible choice 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f12 := p.incompatible choice 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f01 (u : p.key 0) (v : p.key 1) : (sys F p.h.1).Bound 4 := by
    have pair (a) (h : p.key a) : a = 0 ∨ a = 1 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact (f12 v h).elim
      · exact (f04 u h).elim
    refine p.extendedBound (tags 3 (Eight.v 2 2 0 2 0 2 1 1)) (by decide +kernel) (by decide) 5 0 ?_
      (by decide +kernel) 3 t3 (by decide +kernel)
    refine p.enlarge 5 0 5 u ?_ (by decide +kernel)
    intro t w d
    have f := (pair t w).resolve_left d
    subst t
    decide +kernel
  have f02 (u : p.key 0) (v : p.key 2) : (sys F p.h.1).Bound 4 := by
    have pair (a) (h : p.key a) : a = 0 ∨ a = 2 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · decide
      · exact (f12 h v).elim
      · decide
      · exact (f04 u h).elim
    refine p.extendedBound (tags 3 (Eight.v 2 0 2 1 0 1 2 2)) (by decide +kernel) (by decide) 6 0 ?_
      (by decide +kernel) 6 t6 (by decide +kernel)
    refine p.enlarge 6 0 6 u ?_ (by decide +kernel)
    intro t w d
    have f := (pair t w).resolve_left d
    subst t
    decide +kernel
  have f14 (u : p.key 1) (v : p.key 4) : (sys F p.h.1).Bound 4 := by
    have pair (a) (h : p.key a) : a = 1 ∨ a = 4 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · exact (f04 h v).elim
      · decide
      · exact (f12 u h).elim
      · decide
    refine p.extendedBound (tags 3 (Eight.v 0 2 0 1 2 1 2 2)) (by decide +kernel) (by decide) 7 1 ?_
      (by decide +kernel) 7 t7 (by decide +kernel)
    refine p.enlarge 7 1 7 u ?_ (by decide +kernel)
    intro t w d
    have f := (pair t w).resolve_left d
    subst t
    decide +kernel
  have f24 (u : p.key 2) (v : p.key 4) : (sys F p.h.1).Bound 4 := by
    have pair (a) (h : p.key a) : a = 2 ∨ a = 4 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · exact (f04 h v).elim
      · exact (f12 h u).elim
      · decide
      · decide
    refine p.extendedBound (tags 3 (Eight.v 0 0 2 1 2 1 2 2)) (by decide +kernel) (by decide) 7 2 ?_
      (by decide +kernel) 6 t6 (by decide +kernel)
    refine p.enlarge 7 2 7 u ?_ (by decide +kernel)
    intro t w d
    have f := (pair t w).resolve_left d
    subst t
    decide +kernel
  obtain ⟨i,u,_⟩ := p.another 0
  obtain ⟨j,v,d⟩ := p.another i
  rcases choice i u with rfl|rfl|rfl|rfl <;> rcases choice j v with rfl|rfl|rfl|rfl
  · exact (d rfl).elim
  · exact f01 u v
  · exact f02 u v
  · exact (f04 u v).elim
  · exact f01 v u
  · exact (d rfl).elim
  · exact (f12 u v).elim
  · exact f14 u v
  · exact f02 v u
  · exact (f12 v u).elim
  · exact (d rfl).elim
  · exact f24 u v
  · exact (f04 v u).elim
  · exact f14 v u
  · exact f24 v u
  · exact (d rfl).elim

theorem reserve75 (p : Position F x 75) : (sys F p.h.1).Bound 4 := by
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t6 := p.fromRows 6 0 3 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,r,d⟩ := p.another 3
  have eq := (choice j r).resolve_right d
  subst j
  refine p.extendedBound (tags 3 (Eight.v 2 0 1 2 2 0 1 2)) (by decide +kernel) (by decide) 7 0 ?_
    (by decide +kernel) 4 t4 (by decide +kernel)
  refine p.enlarge 7 0 7 r ?_ (by decide +kernel)
  intro t w d
  have f := (choice t w).resolve_left d
  subst t
  decide +kernel

end Relative.Packets.Middle
