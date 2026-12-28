import Relative.MidReserve
import Relative.MidApply
import Relative.MidShift
namespace Relative.Packets.Middle
open Saturation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem joint21 (p : Position F x 21) : (sys F p.h.1).Bound 4 := by
  by_cases h0 : p.key 0
  · have red : ∀ i : I, decide (i = 0) = true → p.key i := by
      intro i h
      rw [of_decide_eq_true h]
      exact h0
    exact p.realize (allow := fun i => decide (i = 0)) (tags 2 (Eight.v 2 0 1 3 0 1 3 3)) red none (by decide +kernel)
  have t1 := p.fromRows 1 2 6 (by decide +kernel)
  have t2 := p.fromRows 2 1 6 (by decide +kernel)
  by_cases h4 : p.key 4
  · exact p.jointBound (tags 3 (Eight.v 0 2 2 0 3 2 1 1)) (by decide +kernel) 4 h4 (by decide)
  by_cases h5 : p.key 5
  · exact p.jointBound (tags 3 (Eight.v 0 2 2 0 2 3 1 1)) (by decide +kernel) 5 h5 (by decide)
  have choice (j) (v : p.key j) : j = 3 ∨ j = 6 ∨ j = 7 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · decide
    · exact (h4 v).elim
    · exact (h5 v).elim
    · decide
    · decide
  by_cases h7 : p.key 7
  · have ext37 : p.add 3 7 := by
      refine p.enlarge 3 7 3 h7 ?_ (by decide +kernel)
      intro t r n
      rcases choice t r with rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (n rfl).elim
    exact (p.mismatch 1 2 (by decide +kernel)
      (p.spill choice 3 7 1 2 (by decide +kernel) ext37 (by decide +kernel))
      (p.spill choice 3 7 2 1 (by decide +kernel) ext37 (by decide +kernel))).elim
  have pair (t) (r : p.key t) : t = 3 ∨ t = 6 := by
    rcases choice t r with e|e|e
    · exact .inl e
    · exact .inr e
    · subst t;exact (h7 r).elim
  obtain ⟨i,u,d⟩ := p.another 3
  have eq := (pair i u).resolve_left d
  subst i
  have ext06 : p.add 0 6 := by
    refine p.enlarge 0 6 0 u ?_ (by decide +kernel)
    intro t r n
    have e := (pair t r).resolve_right n
    subst t
    decide +kernel
  exact (p.mismatch 4 5 (by decide +kernel)
    (p.spill pair 0 6 4 5 (by decide +kernel) ext06 (by decide +kernel))
    (p.spill pair 0 6 5 4 (by decide +kernel) ext06 (by decide +kernel))).elim

theorem joint68 (p : Position F x 68) : (sys F p.h.1).Bound 4 := by
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t5 := p.fromRows 5 0 6 (by decide +kernel)
  have t6 := p.fromRows 6 0 2 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  by_cases h3 : p.key 3
  · exact p.jointBound (tags 3 (Eight.v 2 0 1 3 2 2 0 1)) (by decide +kernel) 3 h3 (by decide)
  by_cases h4 : p.key 4
  · exact p.jointBound (tags 3 (Eight.v 2 0 1 2 3 2 0 1)) (by decide +kernel) 4 h4 (by decide)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · decide
    · exact (h3 v).elim
    · exact (h4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨v,r,d⟩ := p.another 1
  have eq := (choice v r).resolve_left d
  subst v
  obtain ⟨u,l,f⟩ := p.another 2
  have eql := (choice u l).resolve_right f
  subst u
  exact (p.incompatible choice 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) l r).elim

theorem joint70 (p : Position F x 70) : (sys F p.h.1).Bound 4 := by
  by_cases h0 : p.key 0
  · have red : ∀ i : I, decide (i = 0) = true → p.key i := by
      intro i h
      rw [of_decide_eq_true h]
      exact h0
    exact p.realize (allow := fun i => decide (i = 0)) (tags 2 (Eight.v 2 0 1 3 3 0 1 3)) red none (by decide +kernel)
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  by_cases h5 : p.key 5
  · exact p.jointBound (tags 3 (Eight.v 0 2 2 0 1 3 2 1)) (by decide +kernel) 5 h5 (by decide)
  by_cases h6 : p.key 6
  · exact p.jointBound (tags 3 (Eight.v 0 2 2 0 1 2 3 1)) (by decide +kernel) 6 h6 (by decide)
  have choice (j) (v : p.key j) : j = 3 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · decide
    · decide
    · exact (h5 v).elim
    · exact (h6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨v,r,d⟩ := p.another 3
  have eq := (choice v r).resolve_left d
  subst v
  obtain ⟨u,l,f⟩ := p.another 4
  have eql := (choice u l).resolve_right f
  subst u
  exact (p.incompatible choice 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) l r).elim

theorem joint119 (p : Position F x 119) : (sys F p.h.1).Bound 4 := by
  have t1 := p.fromRows 1 3 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 4 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  by_cases h5 : p.key 5
  · exact p.jointBound (tags 3 (Eight.v 0 2 1 2 0 3 2 1)) (by decide +kernel) 5 h5 (by decide)
  by_cases h6 : p.key 6
  · exact p.jointBound (tags 3 (Eight.v 0 2 1 2 0 2 3 1)) (by decide +kernel) 6 h6 (by decide)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (h5 v).elim
    · exact (h6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨v,r,d⟩ := p.another 0
  have eq := (choice v r).resolve_left d
  subst v
  refine p.extendedBound (tags 3 (Eight.v 2 0 2 1 2 0 1 2)) (by decide +kernel) (by decide) 4 2 ?_
    (by decide +kernel) 4 t4 (by decide +kernel)
  refine p.enlarge 4 2 4 r ?_ (by decide +kernel)
  intro t h n
  have f := (choice t h).resolve_right n
  subst t
  decide +kernel

theorem joint154 (p : Position F x 154) : (sys F p.h.1).Bound 4 := by
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t3 := p.fromRows 3 2 4 (by decide +kernel)
  have t4 := p.fromRows 4 1 2 (by decide +kernel)
  have t5 := p.fromRows 5 0 2 (by decide +kernel)
  by_cases h6 : p.key 6
  · exact p.jointBound (tags 3 (Eight.v 0 1 2 2 0 1 3 2)) (by decide +kernel) 6 h6 (by decide)
  by_cases h7 : p.key 7
  · exact p.jointBound (tags 3 (Eight.v 0 1 2 2 0 1 2 3)) (by decide +kernel) 7 h7 (by decide)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (h6 v).elim
    · exact (h7 v).elim
  obtain ⟨v,r,d⟩ := p.another 0
  have eq := (choice v r).resolve_left d
  subst v
  refine p.extendedBound (tags 3 (Eight.v 2 2 0 1 2 2 0 1)) (by decide +kernel) (by decide) 4 1 ?_
    (by decide +kernel) 4 t4 (by decide +kernel)
  refine p.enlarge 4 1 4 r ?_ (by decide +kernel)
  intro t h n
  have f := (choice t h).resolve_right n
  subst t
  decide +kernel

end Relative.Packets.Middle
