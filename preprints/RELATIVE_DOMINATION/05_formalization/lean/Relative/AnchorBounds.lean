import Relative.AnchorCert
import Relative.Words

namespace Relative.AnchorTree
open Bits Static Finset

def rows := List.finRange 11
def providers := List.finRange 17
def flag (p : P) := input 17 p.val
def horizontal (x : X) := anyW providers (fun p => if hit p x then flag p else 0)
def forceW (m : ℕ) :=
  anyW rows (fun x => if m.testBit x.val then flag (real x) else 0) |||
  neg 17 (anyW rows (fun x => if m.testBit x.val then neg 17 (horizontal x) else 0))
def cost := providers.map flag
variable {n : ℕ} (b : Fin n → ℕ)
def member (c : Fin n) (x : X) := (b c).testBit x.val = true
def bad (h : ℕ) :=
  neg 17 (ge 17 cost (h+1)) &&&
  more 17 ((List.finRange n).map (fun c => forceW (b c))) cost 0

variable {A : Finset P} {i : ℕ}

theorem encodeMask (A : Finset P) :
    ∃ i < 2^17, ∀ p, sat i (flag p) ↔ p ∈ A := by
  obtain ⟨i,lt,e⟩ := realize 17 (fun j => if h : j < 17 then (⟨j,h⟩ : P) ∈ A else False)
  exact ⟨i,lt,fun p => by simp [flag,e _ p.isLt,p.isLt]⟩

theorem horizontalSpec (e : ∀ p, sat i (flag p) ↔ p ∈ A) (x : X) :
    sat i (horizontal x) ↔ ∃ p ∈ A, hit p x := by
  rw [horizontal,anySpec]
  simp only [providers,List.mem_finRange,true_and]
  apply exists_congr; intro p
  by_cases t : hit p x <;> simp [t,e]

theorem forceSpec (lt : i < 2^17) (e : ∀ p, sat i (flag p) ↔ p ∈ A) (c : Fin n) :
    sat i (forceW (b c)) ↔ c ∈ forced real hit (member b) A := by
  classical
  simp only [forceW,disj,anySpec,invert lt,rows,List.mem_finRange,true_and,forced,mem_filter,
    mem_univ,Force,member]
  apply or_congr
  · apply exists_congr; intro x
    cases z : (b c).testBit x.val <;> simp [e]
  · rw [not_exists]
    apply forall_congr';intro x
    cases z : (b c).testBit x.val <;> simp [invert lt,horizontalSpec e]

theorem good (h : ℕ) (small : n ≤ 5) (no : bad b h = 0)
    (nonempty : ∀ c, ∃ x, member b c x)
    (unique : ∀ c d x, member b c x → member b d x → c = d) :
    Anchors real hit (fun a => a.card ≤ h) (member b) := by
  refine ⟨nonempty,unique,?_⟩
  intro a ha
  obtain ⟨j,lt,e⟩ := encodeMask a
  have t : ¬ sat j (bad b h) := by rw [no];exact zero _
  have k : wt j cost = a.card :=
    Bits.weight j providers flag a (List.nodup_finRange _) (List.toFinset_finRange _) e
  have u := Bits.weight j (List.finRange n) (fun c => forceW (b c))
    (forced real hit (member b) a) (List.nodup_finRange _) (List.toFinset_finRange _) (forceSpec b lt e)
  have l := u.le.trans ((card_le_univ _).trans (by simpa using small : Fintype.card (Fin n) ≤ 5))
  rw [bad,conj,invert lt,geSpec lt,moreSpec lt _ _ _ l,k,u] at t
  omega

def fiveSets (c : C) := [3,72,528,384,1024][c.val]!
def fourSets (c : Fin 4) := [1,48,1408,512][c.val]!

theorem twoRows : Anchors real hit (fun a => a.card ≤ 2) (member fiveSets) := by
  apply good _ _ (by decide) (by decide +kernel)
  · unfold member;decide +kernel
  · unfold member;decide +kernel

theorem fourAny : Anchors real hit (fun _ => True) (member fourSets) := by
  have g := good fourSets 17 (by decide) (by decide +kernel)
    (by unfold member;decide +kernel) (by unfold member;decide +kernel)
  exact ⟨g.1,g.2.1,fun A _ => g.2.2 A (card_le_univ A)⟩

theorem upper {D : Type} [Fintype D] (K : D → X → Prop)
    (h : Anchors real hit (fun a => a.card ≤ 3) K) : Fintype.card D ≤ 4 := by
  classical
  by_contra fail
  let f : C ↪ D := (Fin.castLEEmb (show 5 ≤ Fintype.card D by omega)).trans
    (Fintype.equivFin D).symm.toEmbedding
  apply noFive (fun i => K (f i))
  refine ⟨fun i => h.1 _,fun _ _ x p q => f.injective (h.2.1 _ _ x p q),?_⟩
  intro a m
  rw [← card_image_of_injective _ f.injective]
  refine (card_le_card ?_).trans (h.2.2 a m)
  intro z hz
  obtain ⟨i,t,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2⟩
end Relative.AnchorTree
