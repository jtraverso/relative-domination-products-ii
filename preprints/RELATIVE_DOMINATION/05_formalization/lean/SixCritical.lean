import Relative.RingMirror
import TwoGaps
import Relative.FlexApply
namespace Relative.Packets.Duo
open Saturation
theorem six {X : Type} [Fintype X] {F : Frame X} {x t u : X}
    (h : PairTail F x t u) : (sys F h.sat.1).Bound 4 := by
  rcases twoGaps h with rem|bound
  swap
  · exact bound
  unfold Remains at rem
  rcases rem with p|p
  · exact (Classical.choice p).realize squares (some 7) audit20
  · exact (Classical.choice p).realize stem none audit41
end Relative.Packets.Duo
