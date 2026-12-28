import Relative.MidSplit
namespace Relative.Packets.Middle
open Saturation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

/-- The first partition forces x with 2. In the second, only x needs
protection in color 3. The resulting trace through x and 7 violates rank. -/
theorem watch30 {X : Type} [Fintype X] {F : Frame X} {x : X}
    (p : Position F x 30) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t := p.forceTrace n (tags 3 (Eight.v 2 2 2 2 0 0 1 1))
    [some 4,some 5] [some 6,some 7] [some 0,some 1,some 2,some 3] [none] [some 2,none]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (p.physical _ (some 4) (by decide +kernel)) (p.physical _ (some 7) (by decide +kernel))
    (p.physical _ (some 0) (by decide +kernel)) (p.physical _ none (by decide +kernel))
  have u := p.forceWatched (lite := true) n (tags 3 (Eight.v 0 1 3 0 1 2 2 2))
    [some 0,some 3] [some 1,some 4] [some 5,some 6,some 7] [some 2,none] [some 7,none]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (p.physical _ (some 3) (by decide +kernel)) (p.physical _ (some 4) (by decide +kernel))
    (p.physical _ (some 6) (by decide +kernel)) t
  exact p.triple [some 0,some 1,some 2] [some 3,some 4,some 5,some 6] [some 7,none]
    (by decide) (p.physical _ (some 2) (by decide +kernel))
    (p.physical _ (some 5) (by decide +kernel)) u
end Relative.Packets.Middle
