import Relative.CompactUpper
import Relative.SupportBound
import Relative.PairBound
import Relative.Extension
import Relative.Product
import Relative.Geometry
import Relative.Primal
import Relative.Static

namespace Relative
open Finset SimpleGraph

/-- All assertions of the mixed family, with no hypothesis about a
profile certificate or a separate instance of the product inequality. -/
theorem mixed (a : ℕ) (ha : 0 < a) :
    (family a).Connected ∧
    gamma (closed (family a)) univ = 7*a ∧
    (∀ S, Packing (family a) S → S.card ≤ 3) ∧
    (∃ S, Packing (family a) S ∧ S.card = 3) ∧
    (Multi (@chooseSite a) 24 ∧ Fintype.card (Fin a × Fin 131) = 131*a ∧
      ∀ (O : Type) [Fintype O] (f : O → V a) (k : ℕ), Multi f k →
        (131*a)*k ≤ Fintype.card O * 24) ∧
    (∀ (H : Type) [Fintype H] (J : SimpleGraph H) (R : Finset H),
      gamma (closed (family a)) univ * gamma (closed J) R ≤
        gamma (closed (family a □ J)) (univ ×ˢ R)) :=
  ⟨connected ha,exactRank a,packingUpper,packingLower ha,exactFraction a,
   fun _ _ J R => vizing a J R⟩

end Relative
