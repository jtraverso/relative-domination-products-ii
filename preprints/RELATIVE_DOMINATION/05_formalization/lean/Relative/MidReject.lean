import Relative.MidForce
namespace Relative.Packets.Middle
open Saturation
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option Elab.async false
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem reject18 (p : Position F x 18) : False := by
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 6 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 3 (by decide +kernel)
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 3 4 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 0 4 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 0 4 0 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 4
    rcases choice j v with rfl|rfl
    · refine p.enlarge 4 0 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · exact (n rfl).elim
      · decide +kernel
    · exact (d rfl).elim

theorem reject20 (p : Position F x 20) : False := by
  have t4 := p.fromRows 4 0 6 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 6 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 3 (by decide +kernel)
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 3 4 (by decide +kernel)
  have t0 := p.fromRows 0 4 5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject52 (p : Position F x 52) : False := by
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 3 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · decide
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 3 4 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 3 4 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 3 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject59 (p : Position F x 59) : False := by
  have t7 := p.fromRows 7 4 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 6 (by decide +kernel)
  have t2 := p.fromRows 2 3 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 1 4 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject64 (p : Position F x 64) : False := by
  have t7 := p.fromRows 7 0 6 (by decide +kernel)
  have t6 := p.fromRows 6 0 2 (by decide +kernel)
  have t3 := p.fromRows 3 4 5 (by decide +kernel)
  have t4 := p.fromRows 4 2 6 (by decide +kernel)
  have t2 := p.fromRows 2 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 6 7 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  exact d (choice j v)

theorem reject66 (p : Position F x 66) : False := by
  have t7 := p.fromRows 7 4 5 (by decide +kernel)
  have t6 := p.fromRows 6 0 2 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 6 (by decide +kernel)
  have t2 := p.fromRows 2 3 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 1 4 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject71 (p : Position F x 71) : False := by
  have t7 := p.fromRows 7 0 2 (by decide +kernel)
  have t6 := p.fromRows 6 0 7 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t0 := p.fromRows 0 6 7 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 3 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · decide
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 3 4 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 3 4 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 3 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject74 (p : Position F x 74) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t3 := p.fromRows 3 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 2 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 1 2 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 2 1 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject76 (p : Position F x 76) : False := by
  have t7 := p.fromRows 7 0 2 (by decide +kernel)
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 3
  exact d (choice j v)

theorem reject77 (p : Position F x 77) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 3 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t3 := p.fromRows 3 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 2 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 1 2 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 2 1 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject78 (p : Position F x 78) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t3 := p.fromRows 3 4 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t0 := p.fromPair 0 5 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject79 (p : Position F x 79) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t2 := p.fromRows 2 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t3 := p.fromRows 3 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject92 (p : Position F x 92) : False := by
  have t6 := p.fromRows 6 0 3 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 6 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t1 := p.fromRows 1 3 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t7 := p.fromPair 7 0 t5 t6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 2
  exact d (choice j v)

theorem reject93 (p : Position F x 93) : False := by
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t5 := p.fromRows 5 2 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 4 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t1 := p.fromRows 1 3 6 (by decide +kernel)
  have t2 := p.fromRows 2 4 5 (by decide +kernel)
  have t7 := p.fromPair 7 0 t5 t6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject94 (p : Position F x 94) : False := by
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t5 := p.fromRows 5 2 7 (by decide +kernel)
  have t7 := p.fromRows 7 0 6 (by decide +kernel)
  have t3 := p.fromRows 3 1 4 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t1 := p.fromRows 1 3 6 (by decide +kernel)
  have t2 := p.fromRows 2 4 5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject96 (p : Position F x 96) : False := by
  have t6 := p.fromRows 6 0 3 (by decide +kernel)
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t2 := p.fromRows 2 3 5 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t0 := p.fromPair 0 5 t2 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 3 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 1 3 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · refine p.enlarge 3 1 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · exact (n rfl).elim
      · decide +kernel
    · exact (d rfl).elim

theorem reject98 (p : Position F x 98) : False := by
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t3 := p.fromRows 3 2 4 (by decide +kernel)
  have t5 := p.fromRows 5 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 4 5 (by decide +kernel)
  have t0 := p.fromPair 0 5 t2 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  exact d (choice j v)

theorem reject99 (p : Position F x 99) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t4 := p.fromRows 4 1 6 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 2 ∨ j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · decide
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 2 3 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 2
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 2 3 2 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · refine p.enlarge 3 2 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · exact (n rfl).elim
      · decide +kernel
    · exact (d rfl).elim

theorem reject100 (p : Position F x 100) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 0 4 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t4 := p.fromRows 4 1 6 (by decide +kernel)
  have t3 := p.fromRows 3 2 4 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 2
  exact d (choice j v)

theorem reject103 (p : Position F x 103) : False := by
  have t6 := p.fromRows 6 0 7 (by decide +kernel)
  have t7 := p.fromRows 7 2 3 (by decide +kernel)
  have t4 := p.fromRows 4 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 4 5 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 3 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 1 3 1 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 3
    rcases choice j v with rfl|rfl
    · refine p.enlarge 3 1 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · exact (n rfl).elim
      · decide +kernel
    · exact (d rfl).elim

theorem reject114 (p : Position F x 114) : False := by
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 7 (by decide +kernel)
  have t1 := p.fromRows 1 3 7 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t3 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 2
  exact d (choice j v)

theorem reject120 (p : Position F x 120) : False := by
  have t7 := p.fromRows 7 0 3 (by decide +kernel)
  have t6 := p.fromRows 6 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 7 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t1 := p.fromRows 1 3 7 (by decide +kernel)
  have t0 := p.fromRows 0 6 7 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 2
  exact d (choice j v)

theorem reject121 (p : Position F x 121) : False := by
  have t7 := p.fromRows 7 1 5 (by decide +kernel)
  have t6 := p.fromRows 6 2 5 (by decide +kernel)
  have t3 := p.fromRows 3 1 7 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t1 := p.fromRows 1 3 7 (by decide +kernel)
  have t2 := p.fromRows 2 4 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject122 (p : Position F x 122) : False := by
  have t7 := p.fromRows 7 1 5 (by decide +kernel)
  have t6 := p.fromRows 6 2 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t3 := p.fromRows 3 1 7 (by decide +kernel)
  have t4 := p.fromRows 4 2 3 (by decide +kernel)
  have t1 := p.fromRows 1 3 7 (by decide +kernel)
  have t2 := p.fromRows 2 4 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject126 (p : Position F x 126) : False := by
  have t7 := p.fromRows 7 1 4 (by decide +kernel)
  have t6 := p.fromRows 6 2 3 (by decide +kernel)
  have t4 := p.fromRows 4 1 5 (by decide +kernel)
  have t5 := p.fromRows 5 2 4 (by decide +kernel)
  have t2 := p.fromRows 2 4 5 (by decide +kernel)
  have t1 := p.fromRows 1 4 7 (by decide +kernel)
  have t3 := p.fromPair 3 1 t4 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject127 (p : Position F x 127) : False := by
  have t6 := p.fromRows 6 1 4 (by decide +kernel)
  have t5 := p.fromRows 5 1 7 (by decide +kernel)
  have t4 := p.fromRows 4 2 6 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t7 := p.fromRows 7 3 5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · exact p.direct 1 4 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject131 (p : Position F x 131) : False := by
  have t7 := p.fromRows 7 1 4 (by decide +kernel)
  have t4 := p.fromRows 4 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t6 := p.fromRows 6 3 5 (by decide +kernel)
  have t5 := p.fromRows 5 3 6 (by decide +kernel)
  have t3 := p.fromPair 3 2 t4 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · exact p.direct 1 4 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject132 (p : Position F x 132) : False := by
  have t7 := p.fromRows 7 1 4 (by decide +kernel)
  have t6 := p.fromRows 6 3 5 (by decide +kernel)
  have t4 := p.fromRows 4 2 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t5 := p.fromRows 5 3 6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · exact p.direct 1 4 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject133 (p : Position F x 133) : False := by
  have t7 := p.fromRows 7 0 2 (by decide +kernel)
  have t5 := p.fromRows 5 1 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · exact p.direct 1 4 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject134 (p : Position F x 134) : False := by
  have t7 := p.fromRows 7 3 6 (by decide +kernel)
  have t5 := p.fromRows 5 1 4 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t1 := p.fromRows 1 4 5 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have t4 := p.fromPair 4 2 t3 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject135 (p : Position F x 135) : False := by
  have t7 := p.fromRows 7 3 6 (by decide +kernel)
  have t5 := p.fromRows 5 1 4 (by decide +kernel)
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t1 := p.fromRows 1 4 5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject136 (p : Position F x 136) : False := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t6 := p.fromRows 6 1 4 (by decide +kernel)
  have t5 := p.fromRows 5 1 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · exact p.direct 1 4 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject138 (p : Position F x 138) : False := by
  have t7 := p.fromRows 7 0 3 (by decide +kernel)
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 1 4 (by decide +kernel)
  · exact p.direct 1 4 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 4 1 4 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject139 (p : Position F x 139) : False := by
  have t7 := p.fromRows 7 3 5 (by decide +kernel)
  have t6 := p.fromRows 6 1 4 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t4 := p.fromPair 4 2 t3 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject140 (p : Position F x 140) : False := by
  have t7 := p.fromRows 7 3 5 (by decide +kernel)
  have t6 := p.fromRows 6 1 4 (by decide +kernel)
  have t5 := p.fromRows 5 1 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject144 (p : Position F x 144) : False := by
  have t6 := p.fromRows 6 0 7 (by decide +kernel)
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 2 ∨ j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · decide
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 2 3 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 2 3 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
      · decide +kernel
    · refine p.enlarge 2 3 2 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (n rfl).elim
  · obtain ⟨j,v,d⟩ := p.another 1
    rcases choice j v with rfl|rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 3 2 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl|rfl
      · decide +kernel
      · exact (n rfl).elim
      · decide +kernel
    · refine p.enlarge 3 2 2 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact (n rfl).elim

theorem reject145 (p : Position F x 145) : False := by
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t6 := p.fromRows 6 1 5 (by decide +kernel)
  have t3 := p.fromRows 3 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 5 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  exact d (choice j v)

theorem reject150 (p : Position F x 150) : False := by
  have t5 := p.fromRows 5 3 7 (by decide +kernel)
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t4 := p.fromRows 4 1 2 (by decide +kernel)
  have t3 := p.fromRows 3 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 4 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have t7 := p.fromPair 7 0 t5 t6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject151 (p : Position F x 151) : False := by
  have t5 := p.fromRows 5 2 6 (by decide +kernel)
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t6 := p.fromRows 6 1 5 (by decide +kernel)
  have t4 := p.fromRows 4 3 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 5 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  exact d (choice j v)

theorem reject153 (p : Position F x 153) : False := by
  have t5 := p.fromRows 5 3 6 (by decide +kernel)
  have t6 := p.fromRows 6 0 7 (by decide +kernel)
  have t4 := p.fromRows 4 3 7 (by decide +kernel)
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t1 := p.fromRows 1 4 7 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t3 := p.fromPair 3 2 t4 t5 (by decide +kernel)
  have t2 := p.fromPair 2 3 t4 t5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject155 (p : Position F x 155) : False := by
  have t5 := p.fromRows 5 3 6 (by decide +kernel)
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t4 := p.fromRows 4 1 3 (by decide +kernel)
  have t3 := p.fromRows 3 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 5 (by decide +kernel)
  have t1 := p.fromRows 1 4 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject156 (p : Position F x 156) : False := by
  have t5 := p.fromRows 5 3 6 (by decide +kernel)
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t6 := p.fromRows 6 1 5 (by decide +kernel)
  have t4 := p.fromRows 4 3 7 (by decide +kernel)
  have t3 := p.fromRows 3 2 5 (by decide +kernel)
  have t2 := p.fromRows 2 3 5 (by decide +kernel)
  have t1 := p.fromRows 1 4 7 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject157 (p : Position F x 157) : False := by
  have t7 := p.fromRows 7 2 6 (by decide +kernel)
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t5 := p.fromRows 5 3 4 (by decide +kernel)
  have t3 := p.fromRows 3 4 5 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 2 3 (by decide +kernel)
  · exact p.direct 2 3 0 (by decide +kernel)
  · obtain ⟨j,v,d⟩ := p.another 0
    rcases choice j v with rfl|rfl
    · exact (d rfl).elim
    · refine p.enlarge 3 2 3 v ?_ (by decide +kernel)
      intro j t n
      rcases choice j t with rfl|rfl
      · decide +kernel
      · exact (n rfl).elim

theorem reject159 (p : Position F x 159) : False := by
  have t5 := p.fromRows 5 3 4 (by decide +kernel)
  have t6 := p.fromRows 6 2 7 (by decide +kernel)
  have t4 := p.fromRows 4 1 3 (by decide +kernel)
  have t7 := p.fromRows 7 1 6 (by decide +kernel)
  have t3 := p.fromRows 3 4 5 (by decide +kernel)
  have t1 := p.fromRows 1 4 7 (by decide +kernel)
  have t2 := p.fromPair 2 3 t4 t5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject163 (p : Position F x 163) : False := by
  have t6 := p.fromRows 6 1 5 (by decide +kernel)
  have t7 := p.fromRows 7 3 4 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 5 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  exact d (choice j v)

theorem reject165 (p : Position F x 165) : False := by
  have t5 := p.fromRows 5 3 4 (by decide +kernel)
  have t7 := p.fromRows 7 2 6 (by decide +kernel)
  have t4 := p.fromRows 4 3 6 (by decide +kernel)
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t3 := p.fromRows 3 4 5 (by decide +kernel)
  have t1 := p.fromRows 1 4 6 (by decide +kernel)
  have t2 := p.fromPair 2 3 t4 t5 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject167 (p : Position F x 167) : False := by
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t7 := p.fromRows 7 1 3 (by decide +kernel)
  have t5 := p.fromRows 5 3 4 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  have t1 := p.fromPair 1 4 t5 t6 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

theorem reject168 (p : Position F x 168) : False := by
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t7 := p.fromRows 7 3 4 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t2 := p.fromRows 2 3 7 (by decide +kernel)
  have t0 := p.fromRows 0 5 6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  have t1 := p.fromPair 1 4 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 0
  exact d (choice j v)

def removed : List Idx := [18, 20, 52, 59, 64, 66, 71, 74, 76, 77, 78, 79, 92, 93, 94, 96, 98, 99, 100, 103, 114, 120, 121, 122, 126, 127, 131, 132, 133, 134, 135, 136, 138, 139, 140, 144, 145, 150, 151, 153, 155, 156, 157, 159, 163, 165, 167, 168]

theorem survives {k : Idx} (p : Position F x k) : k ∉ removed := by
  intro b
  simp only [removed,List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject18 p
  · exact reject20 p
  · exact reject52 p
  · exact reject59 p
  · exact reject64 p
  · exact reject66 p
  · exact reject71 p
  · exact reject74 p
  · exact reject76 p
  · exact reject77 p
  · exact reject78 p
  · exact reject79 p
  · exact reject92 p
  · exact reject93 p
  · exact reject94 p
  · exact reject96 p
  · exact reject98 p
  · exact reject99 p
  · exact reject100 p
  · exact reject103 p
  · exact reject114 p
  · exact reject120 p
  · exact reject121 p
  · exact reject122 p
  · exact reject126 p
  · exact reject127 p
  · exact reject131 p
  · exact reject132 p
  · exact reject133 p
  · exact reject134 p
  · exact reject135 p
  · exact reject136 p
  · exact reject138 p
  · exact reject139 p
  · exact reject140 p
  · exact reject144 p
  · exact reject145 p
  · exact reject150 p
  · exact reject151 p
  · exact reject153 p
  · exact reject155 p
  · exact reject156 p
  · exact reject157 p
  · exact reject159 p
  · exact reject163 p
  · exact reject165 p
  · exact reject167 p
  · exact reject168 p
end Relative.Packets.Middle
