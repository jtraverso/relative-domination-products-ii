import Relative.MidProof80
import OneIsolate
import Relative.MidNarrow
import Relative.MidRank
import Relative.MidSound
import Relative.MidCases
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
theorem listed {X : Type} [Fintype X] {F : Frame X} {x : X}
    (h : Active F x) : Listed F x := by
  letI : Fintype (I ≃ outside x) := Fintype.ofInjective
    (fun f : I ≃ outside x => (f : I → outside x)) (fun _ _ eq => Equiv.ext (congrFun eq))
  obtain ⟨e,_,b⟩ := exists_max_image univ
    (fun g : I ≃ outside x => Score (ShapeTree.entries F g) Eight.order)
    ⟨(equivFinOfCardEq h.size).symm,mem_univ _⟩
  apply Middle.sound h e (fun g => b g (mem_univ _)) fullTree _ passed
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i j m
  have q : i = j := beq_iff_eq.mp m
  subst j
  exact h.sat.1.1 _
end
end Relative.Packets.Middle

namespace Relative.Saturation
open Finset Packets
open scoped Classical
noncomputable section

def TailSide (F : Frame X9) (x : X9) :=
    (K F x ∈ F.2 ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (T F x ∈ F.2 ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 5)

theorem tailSide {F : Frame X9} (h : Saturated F) {x}
    (a : MiddleCases F x) : TailSide F x := by
  rcases a with ⟨r,b⟩|⟨r,b⟩
  · exact .inl ⟨coreSupplier h r.1,b⟩
  obtain ⟨s,t,u,v⟩ := r.2
  obtain ⟨w,rfl⟩ := card_eq_one.mp u
  refine .inr ⟨down h (singleton_subset_iff.mp t) ?_,b⟩
  intro y l
  obtain ⟨i,m,g⟩ := v y l
  exact mem_singleton.mp m ▸ g

/-- A single finite index type for both ranks. No right graph is enumerated. -/
def Obligation (k : Middle.Idx) :=
  ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → TailSide F x → Escape F x →
    (∀ c, ¬ Pattern F c) → ¬ Nonempty (Flex F x) →
    ∀ e : I ≃ outside x, ShapeTree.entries F e = Middle.matrix k → (sys F h.1).Bound 4

theorem listedGate : Claim 9 ↔ ∀ k, Obligation k := by
  constructor
  · intro q _ F h _ x a _ _ _ _ _ _
    exact nine.mp q F h (by rw [a.1,card_singleton];decide)
  intro q
  rw [middleGate]
  intro F h s x a t g n p _ _ _ _
  by_cases f : Nonempty (Flex F x)
  · exact Flex.bound (Classical.choice f)
  have z : Middle.Active F x :=
    ⟨h,iso _ (by simp [a.1]),n,outsideEight x rfl,
      fun i => (activeIntersection x _).trans (s.2.1 _ (h.1.2.2.1 i)),
      fun _ d => realExit h a g d,p⟩
  obtain ⟨e,k,b⟩ := Middle.listed z
  exact q k F h s x a (tailSide h t) g p f e b
end

theorem finiteGate : Claim 9 ↔ ∀ k ∈ Packets.Middle.remaining, Obligation k := by
  rw [listedGate]
  constructor
  · exact fun q k _ => q k
  intro q k F h s x a t g n b e m
  have l : 2 ≤ (K F x).card := by
    rcases t with ⟨_,u,_⟩|⟨_,u,_⟩ <;> omega
  let p : Middle.Position F x k :=
    ⟨h,iso _ (by simp [a.1]),e,m,l,fun y w z v => a.2.2.2.2 y w z v⟩
  rcases Middle.narrow p with r|r
  · exact q k r F h s x a t g n b e m
  exact r

/-- The nine-target bound, with every middle layout discharged. -/
theorem claimNine : Claim 9 := by
  apply finiteGate.mpr
  intro k hk
  have eq : k = 80 := by simpa [Packets.Middle.remaining] using hk
  subst k
  intro F h s x a t g n b e m
  have l : 2 ≤ (K F x).card := by
    rcases t with ⟨_,u,_⟩|⟨_,u,_⟩ <;> omega
  let p : Middle.Position F x 80 :=
    ⟨h,iso _ (by simp [a.1]),e,m,l,fun y w z v => a.2.2.2.2 y w z v⟩
  exact Middle.split80 p
end Relative.Saturation
