import FullCore
import Relative.RingShift
import Relative.SevenCases
import Relative.SevenOK
namespace Relative.Packets.Short
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section

theorem oneGap {X : Type} [Fintype X] {F : Frame X} {x t : X}
    (h : SingleTail F x t) : (sys F h.sat.1).Bound 4 := by
  letI : Fintype (I ≃ outside x) := Fintype.ofInjective
    (fun f : I ≃ outside x => (f : I → outside x)) (fun _ _ eq => Equiv.ext (congrFun eq))
  obtain ⟨e,_,b⟩ := exists_max_image univ
    (fun g : I ≃ outside x => Score (ShapeTree.entries F g) Eight.order)
    ⟨(equivFinOfCardEq h.size).symm,mem_univ _⟩
  have g : Ring F x := by
    apply Short.sound h e valid (fun g => b g (mem_univ _)) fullTree _ passed
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i j m
    have q : i = j := beq_iff_eq.mp m
    subst j
    exact h.sat.1.1 _
  exact ringTwoGaps h.sat h.single g t t (fun y m d _ => h.red y m d)
end
end Relative.Packets.Short
