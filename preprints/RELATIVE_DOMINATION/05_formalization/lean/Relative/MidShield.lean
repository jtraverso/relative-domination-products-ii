import Relative.MidApply
namespace Relative.Packets.Middle
open Saturation
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {X : Type} [Fintype X] {F : Frame X} {x : X}
theorem shield110 (p : Position F x 110) : (sys F p.h.1).Bound 4 := by
  have t7 := p.fromRows 7 3 5 (by decide +kernel)
  have t5 := p.fromRows 5 0 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 0 0 0 2 1 1 2 2)) t6 rfl (by decide +kernel)

theorem shield129 (p : Position F x 129) : (sys F p.h.1).Bound 4 := by
  have t7 := p.fromRows 7 1 4 (by decide +kernel)
  have t5 := p.fromRows 5 1 6 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 0 0 0 1 2 1 2 2)) t6 rfl (by decide +kernel)

theorem shield158 (p : Position F x 158) : (sys F p.h.1).Bound 4 := by
  have t5 := p.fromRows 5 2 6 (by decide +kernel)
  have t7 := p.fromRows 7 3 4 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 0 0 0 2 1 1 2 2)) t6 rfl (by decide +kernel)

theorem shield162 (p : Position F x 162) : (sys F p.h.1).Bound 4 := by
  have t7 := p.fromRows 7 2 6 (by decide +kernel)
  have t6 := p.fromRows 6 1 7 (by decide +kernel)
  have t4 := p.fromPair 4 1 t6 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 2 0 2 1 2 0 1 2)) t4 rfl (by decide +kernel)

theorem shield166 (p : Position F x 166) : (sys F p.h.1).Bound 4 := by
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t7 := p.fromRows 7 1 3 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 0 2 0 1 0 2 1 2)) t5 rfl (by decide +kernel)

theorem shield173 (p : Position F x 173) : (sys F p.h.1).Bound 4 := by
  have t7 := p.fromRows 7 2 5 (by decide +kernel)
  have t5 := p.fromRows 5 1 7 (by decide +kernel)
  have t6 := p.fromPair 6 0 t5 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 0 0 2 0 1 1 2 2)) t6 rfl (by decide +kernel)

theorem shield175 (p : Position F x 175) : (sys F p.h.1).Bound 4 := by
  have t7 := p.fromRows 7 1 3 (by decide +kernel)
  have t3 := p.fromRows 3 2 7 (by decide +kernel)
  have t4 := p.fromPair 4 2 t3 t7 (by decide +kernel)
  exact p.shield (tags 3 (Eight.v 2 2 0 1 2 0 1 2)) t4 rfl (by decide +kernel)

end Relative.Packets.Middle
