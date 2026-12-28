import Guarded
import Relative.GuardCases
import Relative.GuardSound

namespace Relative.Packets
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section

/-- The cycle is the only remaining real matrix when all eight rows are critical. -/
theorem ringOfCritical {X : Type} [Fintype X] {F : Frame X} {x : X}
    (h : AllCritical F x) : Ring F x := by
  letI : Fintype (I ≃ outside x) := Fintype.ofInjective
    (fun f : I ≃ outside x => (f : I → outside x)) (fun _ _ eq => Equiv.ext (congrFun eq))
  obtain ⟨e,_,b⟩ := exists_max_image univ
    (fun g : I ≃ outside x => Score (ShapeTree.entries F g) Eight.order)
    ⟨(equivFinOfCardEq h.size).symm,mem_univ _⟩
  apply sound h e (fun g => b g (mem_univ _)) fullTree _ passed
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i j m
  have q : i = j := beq_iff_eq.mp m
  subst j
  exact h.sat.1.1 _
end
end Relative.Packets
