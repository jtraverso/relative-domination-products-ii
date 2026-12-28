import Relative.Ordering
import Relative.NineRule
import Relative.Small
namespace Relative.NineCheck
open Finset Saturation
open scoped Classical
noncomputable section
variable {F : Frame V} {D : Finset V} {f : V → V} {z : V} {e : V ≃ V}

def Box (F : Frame V) (e : V ≃ V) (L H : M) :=
  (∀ i j, L i j = true → e j ∈ F.1 (e i)) ∧ (∀ i j, e j ∈ F.1 (e i) → H i j = true)

theorem constants : (∀ i j, floorM i j = true → i = j ∨
    ∃ k, (i = top k ∧ j = bot k) ∨ (i = bot k ∧ j = top k)) ∧
    (∀ i j, ceilM i j = false → ∃ k l, k ≠ l ∧
      ((i = top k ∧ j = bot l) ∨ (i = bot l ∧ j = top k))) := by
  constructor <;> decide +kernel

theorem initial (h : Valid F) (m : Layout F D f) (fit : Fits D f z e) :
    Box F e floorM ceilM := by
  have step i : e (bot i) ∈ F.1 (e (top i)) := by
    rw [fit.2.2];exact (m.2.2.2 _ (fit.2.1 i)).2.2.1
  have priv i j (b : e (bot i) ∈ F.1 (e (top j))) : j = i := by
    rw [fit.2.2] at b
    have d := (m.2.2.2 _ (fit.2.1 i)).2.2.2 _ (fit.2.1 j) b
    have p := congrArg pos (e.injective d)
    rwa [(slots.1 j).2,(slots.1 i).2] at p
  constructor
  · intro i j a
    rcases constants.1 i j a with rfl|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact h.1 _
    · exact step _
    exact h.2.1 _ _ (step _)
  intro i j a
  by_contra q
  obtain ⟨k,l,d,b⟩ := constants.2 i j (Bool.eq_false_iff.mpr q)
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d (priv _ _ a)
  exact d (priv _ _ (h.2.1 _ _ a))

def table (F : Frame V) (e : V ≃ V) : M := fun i j => decide (e j ∈ F.1 (e i))

def MaxScore (F : Frame V) (D : Finset V) (f : V → V) (z : V) (e : V ≃ V) :=
  ∀ u, Fits D f z u → ShapeTree.Score (table F u) order ≤ ShapeTree.Score (table F e) order

theorem chooseBest (F : Frame V) (a : isolated F = ∅) (n : D.card = 4)
    (one : freeRows F D f = {z}) : ∃ e, Fits D f z e ∧ MaxScore F D f z e := by
  letI : Fintype (V ≃ V) := Fintype.ofInjective
    (fun f : V ≃ V => (f : V → V)) (fun _ _ h => Equiv.ext (congrFun h))
  obtain ⟨u,m⟩ := existsFits a n one
  obtain ⟨v,b,g⟩ := exists_max_image (univ.filter (Fits D f z))
    (fun i => ShapeTree.Score (table F i) order) ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  exact ⟨v,(mem_filter.mp b).2,fun i t => g i (mem_filter.mpr ⟨mem_univ _,t⟩)⟩
end
end Relative.NineCheck
