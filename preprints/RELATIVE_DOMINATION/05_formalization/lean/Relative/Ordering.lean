import Relative.RealTree
import Relative.PrivateRows
namespace Relative.NineCheck
open Finset Saturation
open scoped Classical
noncomputable section
variable {F : Frame V} {D : Finset V} {f : V → V} {z : V}

def Fits (D : Finset V) (f : V → V) (z : V) (e : V ≃ V) :=
  e 8 = z ∧ (∀ i, e (top i) ∈ D) ∧ ∀ i, e (bot i) = f (e (top i))

theorem slots : (∀ i, (top i).val < 4 ∧ pos (top i) = i) ∧
    (∀ i, ¬ (bot i).val < 4 ∧ (bot i).val < 8 ∧ pos (bot i) = i) ∧
    (∀ i j x, change i j (change i j x) = x) ∧
    (∀ i j, change i j 8 = 8 ∧
      ∀ k, change i j (top k) = top (ShapeTree.swap i j k) ∧
        change i j (bot k) = bot (ShapeTree.swap i j k)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem freeOf {X : Type} [Fintype X] {F : Frame X} {D : Finset X} {f : X → X}
    (a : isolated F = ∅) {x : X} (q : x ∉ D) (r : ¬ ∃ y ∈ D, f y = x) :
    x ∈ freeRows F D f := by simp [freeRows,active,a,q,r]

theorem existsFits (a : isolated F = ∅) (n : D.card = 4)
    (one : freeRows F D f = {z}) : ∃ e, Fits D f z e := by
  let u : C4 ≃ D := (equivFinOfCardEq n).symm
  let v (x : V) : V := if x.val < 4 then u (pos x)
    else if x.val < 8 then f (u (pos x)) else z
  have t i : v (top i) = (u i).val := by simp [v,(slots.1 i).1,(slots.1 i).2]
  have b i : v (bot i) = f (u i) := by
    obtain ⟨p,q,r⟩ := slots.2.1 i
    simp [v,p,q,r]
  have d (x) (q : x ∈ D) : ∃ i, v (top i) = x := by
    obtain ⟨i,l⟩ := u.surjective ⟨x,q⟩
    exact ⟨i,by rw [t,l]⟩
  have onto : Function.Surjective v := by
    intro x
    by_cases q : x ∈ D
    · obtain ⟨i,h⟩ := d x q
      exact ⟨_,h⟩
    by_cases r : x ∈ D.image f
    · obtain ⟨y,l,rfl⟩ := mem_image.mp r
      obtain ⟨i,h⟩ := d y l
      rw [t] at h
      exact ⟨bot i,by rw [b,h]⟩
    have y : x ∈ freeRows F D f := freeOf a q (fun m => r (mem_image.mpr m))
    rw [one,mem_singleton] at y
    exact ⟨8,y.symm⟩
  let e := Equiv.ofBijective v ⟨(Finite.injective_iff_surjective).mpr onto,onto⟩
  refine ⟨e,rfl,?_,?_⟩
  · intro i;change v (top i) ∈ D;rw [t];exact (u i).property
  intro i;change v (bot i) = f (v (top i));rw [t,b]

theorem rangeTop {e} (fit : Fits D f z e) (n : D.card = 4) :
    ∀ x ∈ D, ∃ i, e (top i) = x := by
  let u := fun i => e (top i)
  have l : Function.Injective u := by
    intro i j q
    have p := congrArg pos (e.injective q)
    rwa [(slots.1 i).2,(slots.1 j).2] at p
  have sub : univ.image u ⊆ D := by
    intro x a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact fit.2.1 i
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ l,n,card_univ];exact le_rfl)
  intro x b
  obtain ⟨i,_,q⟩ := mem_image.mp (show x ∈ univ.image u by rw [eq];exact b)
  exact ⟨_,q⟩

def flip (i j : C4) : V ≃ V :=
  ⟨change i j,change i j,slots.2.2.1 i j,slots.2.2.1 i j⟩

theorem otherFits {e} (fit : Fits D f z e) (i j) : Fits D f z ((flip i j).trans e) := by
  obtain ⟨q,s⟩ := slots.2.2.2 i j
  change e (change i j 8) = z ∧ (∀ k, e (change i j (top k)) ∈ D) ∧
    ∀ k, e (change i j (bot k)) = f (e (change i j (top k)))
  rw [q]
  exact ⟨fit.1,fun k => by rw [(s k).1];exact fit.2.1 _,
    fun k => by rw [(s k).1,(s k).2];exact fit.2.2 _⟩
end
end Relative.NineCheck
