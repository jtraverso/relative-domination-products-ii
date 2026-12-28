import Relative.SixTransfer
import Relative.SevenTree
import Relative.TreeSound
namespace Relative.Saturation
open Finset Physical
open scoped Classical
noncomputable section
abbrev X9 := Fin 9

def Hard (F : Frame X9) := Sparse F ∧ (∀ s ∈ F.2, s.card ≤ 5) ∧
    ¬ ∃ c : X9 → Fin 4, Nonempty (Shared.Kit F c)

theorem reduce : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → (isolated F).card ≤ 2 →
      (sys F h.1).Bound 4 := by
  rw [nine]
  constructor
  · exact fun f F h _ b => f F h b
  intro test F h b
  by_cases n : Sparse F
  · by_cases k : ∃ c : X9 → Fin 4, Nonempty (Shared.Kit F c)
    · obtain ⟨c,⟨p⟩⟩ := k
      exact Shared.shared p h.1.2.2.2 h.1.1
    refine test F h ⟨n,?_,k⟩ b
    intro s m
    have z := small h n m
    change s.card + 4 ≤ 9 at z
    omega
  exact packed h.1 n

def Single {X : Type} [Fintype X] (F : Frame X) (x : X) :=
  isolated F = {x} ∧ Exact F.2 3 (fun z => z ≠ x) ∧
    (∀ y, y ≠ x → Exact F.2 2 (fun z => z ∉ insert x (F.1 y))) ∧
    (∀ s ∈ F.2, x ∈ s → Disjoint s (T F x)) ∧
    (∀ y ∈ T F x, ∀ z ∈ T F x, ({y,z} : Finset X) ∈ F.2)

def Cases (F : Frame X9) :=
  isolated F = ∅ ∨
  ((isolated F).card = 2 ∧ Exact F.2 2 (fun z => z ∉ isolated F)) ∨
  ∃ x, Single F x ∧
    ((T F x = ∅ ∧ (K F x).card = 8) ∨ Rank F.2 3 (fun z => z ∈ T F x) ∨
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 7))

theorem split {F : Frame X9} (h : Saturated F) (n : Sparse F) :
    (isolated F).card ≤ 2 ↔ Cases F := by
  constructor
  · intro b
    rcases (show (isolated F).card = 0 ∨ (isolated F).card = 2 ∨
      (isolated F).card = 1 by omega) with z|z|z
    · exact .inl (card_eq_zero.mp z)
    · exact .inr (.inl ⟨z,twoIsolated h z⟩)
    obtain ⟨x,e⟩ := card_eq_one.mp z
    have m : x ∈ isolated F := by simp [e]
    obtain ⟨y,t⟩ := exists_ne x
    exact .inr (.inr ⟨x,⟨e,core h m t,fun _ => coreTail h m,
      fun _ a u => avoids h a u,fun _ a _ d => bluePairs h n a d⟩,branch h n rfl x⟩)
  rintro (e|⟨e,_⟩|⟨_,⟨e,_⟩,_⟩) <;> simp [e]

/-- A logical equivalence. The right-hand side is the outstanding obligation. -/
theorem remaining : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → Cases F → (sys F h.1).Bound 4 := by
  rw [reduce]
  exact ⟨fun f F h a b => f F h a ((split h a.1).mpr b),
         fun f F h a b => f F h a ((split h a.1).mp b)⟩
theorem tailSeven {X : Type} [Fintype X] {F : Frame X} (h : Saturated F) (n : Sparse F)
    {x} (a : x ∈ isolated F) (r : Rank F.2 3 (fun z => z ∈ T F x))
    (size : (T F x).card ≤ 7) : (sys F h.1).Bound 4 := by
  by_cases l : (T F x).card ≤ 6
  · exact SixCase.tailSix h n a r l
  exact ShapeTree.certify h n r (show (T F x).card = 7 by omega)
    SevenTree.order SevenTree.certificate SevenTree.complete

def LongTail {X : Type} [Fintype X] (F : Frame X) :=
  ∀ x ∈ isolated F, Rank F.2 3 (fun z => z ∈ T F x) →
    K F x = ∅ ∧ (¬ ∃ c, Three.Pattern F (T F x) c) ∧
      ¬ ∃ c, Focus.Rule F (T F x) c

theorem short {F : Frame X9} (h : Saturated F) (n : Sparse F)
    (f : ¬ LongTail F) : (sys F h.1).Bound 4 := by
  by_contra fail
  apply f
  intro x a r
  have e := splitSize F x
  change _ = 9 at e
  constructor
  · by_contra! l
    have z := card_pos.mpr l
    exact fail (tailSeven h n a r (by omega))
  constructor
  · rintro ⟨_,p⟩
    exact fail (Three.transfer h r p)
  rintro ⟨_,p⟩
  exact fail (Three.separateTail (x := x) h (Focus.applyRule h.1 p r))

theorem frontier : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → Cases F → LongTail F →
      (sys F h.1).Bound 4 := by
  rw [remaining]
  constructor
  · exact fun f F h a b _ => f F h a b
  intro f F h a b
  by_cases d : LongTail F
  · exact f F h a b d
  exact short h a.1 d
end
end Relative.Saturation
