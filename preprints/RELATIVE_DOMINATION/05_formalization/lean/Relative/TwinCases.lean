import Relative.TwinLift
namespace Relative.Packets.Middle
open Saturation Finset
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096

variable {X : Type} [Fintype X] {F : Frame X} {x : X}
theorem Position.tailOfMissing {k} (p : Position F x k) (i : I)
    (n : ¬ p.has [some i,none]) : p.blue i := by
  refine mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (p.e i).property).1,?_⟩
  intro d
  apply n
  refine ⟨_,(mem_filter.mp d).2.2,?_⟩
  intro j m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact mem_insert_of_mem (mem_singleton_self _)
  exact mem_insert_self ..

theorem twin7 (p : Position F x 7) : (sys F p.h.1).Bound 4 := by
  have a := p.physical [some 2,some 4,some 6,some 7] (some 6) (by decide +kernel)
  have u := p.tailOfMissing 3 (p.triple [some 0,some 1,some 5] _ _ (by decide)
    (p.physical _ (some 1) (by decide +kernel)) a)
  have v := p.tailOfMissing 5 (p.triple [some 0,some 1,some 3] _ _ (by decide)
    (p.physical _ (some 0) (by decide +kernel)) a)
  exact p.twinBound (tags 3 (Eight.v 0 1 0 2 1 2 2 2)) 3 5 7 (by decide +kernel) u v

theorem twin55 (p : Position F x 55) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have u : p.blue 1 := by
    apply p.tailOfMissing 1
    intro h
    have a := p.forceWatched (lite := true) n (tags 3 (Eight.v 2 3 0 1 2 0 1 2))
      [some 2,some 5] [some 3,some 6] [some 0,some 4,some 7] [some 1,none] [some 4,some 7,none]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (p.physical _ (some 2) (by decide +kernel)) (p.physical _ (some 3) (by decide +kernel))
      (p.physical _ (some 4) (by decide +kernel)) h
    exact p.triple [some 0,some 2] [some 1,some 3,some 5,some 6] _ (by decide)
      (p.physical _ (some 0) (by decide +kernel)) (p.physical _ (some 6) (by decide +kernel)) a
  have v := p.tailOfMissing 3 (p.triple [some 1,some 2,some 5,some 6] [some 0,some 4,some 7] _
    (by decide) (p.physical _ (some 5) (by decide +kernel)) (p.physical _ (some 4) (by decide +kernel)))
  exact n (p.twinBound (tags 3 (Eight.v 0 2 0 2 1 2 2 1)) 1 3 6 (by decide +kernel) u v)
end Relative.Packets.Middle
