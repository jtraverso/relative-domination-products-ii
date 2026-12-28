import Relative.LastLift
namespace Relative.Packets.Middle
open Saturation Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

variable {X : Type} [Fintype X] {F : Frame X} {x : X}

/-- Rows forbidden together with the distinguished row must all go to the
other trace of a two-trace cover. No enumeration of assignments is needed. -/
theorem Position.opposite {k} (p : Position F x k) (a : J) (q : List J)
    (ban : ∀ i ∈ q, ¬ p.has [i,a])
    (split : distribute p.has [a] [] q) : p.has q := by
  have aux (l r t : List J) (ha : a ∈ l) (all : ∀ i ∈ q, i ∈ l ∨ i ∈ r ∨ i ∈ t)
      (h : distribute p.has l r t) : p.has q := by
    induction t generalizing l r with
    | nil =>
      obtain ⟨left,right⟩ := h
      apply p.subset r q _ right
      intro i b
      rcases all i b with g|g|g
      · exact (ban i b (p.subset _ _ (by simp [g,ha]) left)).elim
      · exact g
      exact (List.not_mem_nil g).elim
    | cons j t ih =>
      rcases h with g|g
      · apply ih (j::l) r (List.mem_cons_of_mem _ ha) _ g
        intro i b
        have u := all i b
        simp only [List.mem_cons] at u ⊢
        tauto
      apply ih l (j::r) ha _ g
      intro i b
      have u := all i b
      simp only [List.mem_cons] at u ⊢
      tauto
  exact aux _ _ _ (by simp) (fun _ b => .inr (.inr b)) split

theorem split80 (p : Position F x 80) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have first := p.physical [some 0,some 1,some 2,some 3,some 4] (some 0) (by decide +kernel)
  have second := p.physical [some 0,some 1,some 5,some 6] (some 1) (by decide +kernel)
  have edge := p.physical [some 0,some 4,some 7] (some 4) (by decide +kernel)
  have seven := p.triple _ _ [some 7,none] (by decide) first second
  have no47 := p.triple _ _ [some 4,some 7,none] (by decide) first second
  have no0147 : ¬ p.has [some 0,some 1,some 4,some 7] :=
    fun t147 => no47 (p.forceTrace n (tags 3 (Eight.v 2 2 0 1 2 0 1 2)) [some 2,some 5] [some 3,some 6] [some 0,some 1,some 4,some 7] [none] [some 4,some 7,none]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (p.physical [some 2,some 5] (some 2) (by decide +kernel))
      (p.physical [some 3,some 6] (some 3) (by decide +kernel)) t147
      (p.physical [none] (none) (by decide +kernel)))
  have three : ¬ p.has [some 3,none] :=
    fun t264 => no47 (p.forceWatched (lite := true) n (tags 3 (Eight.v 2 0 1 3 2 0 1 2)) [some 1,some 5] [some 2,some 6] [some 0,some 4,some 7] [some 3,none] [some 4,some 7,none]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (p.physical [some 1,some 5] (some 1) (by decide +kernel))
      (p.physical [some 2,some 6] (some 2) (by decide +kernel))
      (p.physical [some 0,some 4,some 7] (some 4) (by decide +kernel)) t264)
  have two : ¬ p.has [some 2,none] :=
    fun t260 => no47 (p.forceWatched (lite := true) n (tags 3 (Eight.v 2 0 3 1 2 0 1 2)) [some 1,some 5] [some 3,some 6] [some 0,some 4,some 7] [some 2,none] [some 4,some 7,none]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (p.physical [some 1,some 5] (some 1) (by decide +kernel))
      (p.physical [some 3,some 6] (some 3) (by decide +kernel))
      (p.physical [some 0,some 4,some 7] (some 4) (by decide +kernel)) t260)
  have five := p.triple [some 1,some 2,some 3,some 6] _ [some 5,none] (by decide)
    (p.physical _ (some 6) (by decide +kernel)) edge
  have six := p.triple [some 1,some 2,some 3,some 5] _ [some 6,none] (by decide)
    (p.physical _ (some 5) (by decide +kernel)) edge
  have supplier : p.has [some 2,some 3,some 5,some 6] := by
    apply p.opposite none _ _ ((p.splitOff _ none _ (by decide)).resolve_left no0147)
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact two
    · exact three
    · exact five
    exact six
  have one := p.triple _ _ [some 1,none] (by decide) supplier edge
  have red := p.otherRed
  replace red : p.has [some 0,none] := by
    rcases red with h|h|h|h|h|h|h
    · exact h
    · exact (one h).elim
    · exact (two h).elim
    · exact (three h).elim
    · exact (five h).elim
    · exact (six h).elim
    exact (seven h).elim
  exact n (p.lastBound supplier red)
end Relative.Packets.Middle
