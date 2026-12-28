import Critical
import Relative.RingBound

namespace Relative.Packets
open Saturation
theorem fullCore {X : Type} [Fintype X] {F : Frame X} {x : X}
    (h : AllCritical F x) : (sys F h.sat.1).Bound 4 := by
  obtain ⟨e,t⟩ := ringOfCritical h
  exact Wheel.withPairs ⟨h.sat,h.single⟩ e false (t.trans plain.symm) (fun i _ => h.red _ (e i).property)
end Relative.Packets
