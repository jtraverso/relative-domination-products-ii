import Relative.RealBox
namespace Relative.NineCheck
open Finset Saturation
open scoped Classical
noncomputable section
variable {F : Frame V} {D : Finset V} {f : V → V} {z : V} {e : V ≃ V}

theorem sound (h : Saturated F) (sp : Sparse F) (m : Layout F D f)
    (n : D.card = 4) (one : freeRows F D f = {z}) (fit : Fits D f z e)
    (best : MaxScore F D f z e)
    (tri : ∀ i ∈ D, z ∈ F.1 i → z ∉ F.1 (f i))
    (solved : ∀ i : Index, ∀ u : V ≃ V, Realizes F u (graph i) → (sys F h.1).Bound 4)
    (b : Branch) {L H} (box : Box F e L H) (ok : valid L H b = true) :
    (sys F h.1).Bound 4 := by
  induction b generalizing L H with
  | cut i j l r p q =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases w : e j ∈ F.1 (e i)
    · refine q ⟨?_,box.2⟩ ok.2
      intro u v d
      simp only [ShapeTree.more,ShapeTree.edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at d
      rcases d with t|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact box.1 _ _ t
      · exact w
      exact h.1.2.1 _ _ w
    refine p ⟨box.1,?_⟩ ok.1
    intro u v d
    have t : ¬ ShapeTree.edge i j u v = true := by
      simp only [ShapeTree.edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact w d
      exact w (h.1.2.1 _ _ d)
    simp [ShapeTree.less,box.2 u v d,Bool.eq_false_iff.mpr t]
  | none =>
    rw [valid,decide_eq_true_eq] at ok
    have a : z ∈ active F := by
      have p : z ∈ freeRows F D f := by simp [one]
      simp only [freeRows,mem_sdiff] at p
      exact p.1
    obtain ⟨x,l,w⟩ := m.2.1 z a
    obtain ⟨i,rfl⟩ := rangeTop fit n x l
    have v := box.2 (top i) 8 (fit.1.symm ▸ w)
    rw [ok] at v
    contradiction
  | tri i =>
    rw [valid,Bool.and_eq_true] at ok
    have l := box.1 _ _ ok.1
    have r := box.1 _ _ ok.2
    rw [fit.1] at l
    rw [fit.1,fit.2.2] at r
    exact (tri _ (fit.2.1 i) l r).elim
  | big i u =>
    rw [valid,decide_eq_true_eq] at ok
    have l : univ.image (fun j => e (u j)) ⊆ F.1 (e i) := by
      intro x a
      obtain ⟨j,_,rfl⟩ := mem_image.mp a
      exact box.1 _ _ (ok.2 j)
    have q := card_le_card l
    have inj : Function.Injective (fun j => e (u j)) := fun j k t => ok.1 j k (e.injective t)
    rw [card_image_of_injective _ inj,card_univ] at q
    change 6 ≤ _ at q
    have r := Saturation.small h sp (h.1.2.2.1 (e i))
    change _ ≤ 9 at r
    omega
  | dom i j k =>
    rw [valid,decide_eq_true_eq] at ok
    exact (noThree h.1 e (h.1.2.2.1 (e i)) (h.1.2.2.1 (e j)) (h.1.2.2.1 (e k))
      (fun z => (ok z).imp (box.1 _ _) (fun v => v.imp (box.1 _ _) (box.1 _ _)))).elim
  | swap i j =>
    rw [valid,decide_eq_true_eq] at ok
    have l : ShapeTree.Bound (ShapeTree.relabel L (change i j)) (table F ((flip i j).trans e)) :=
      fun _ _ a => decide_eq_true (box.1 _ _ a)
    have u : ShapeTree.Bound (table F e) H := fun _ _ a => box.2 _ _ (of_decide_eq_true a)
    exact (not_lt_of_ge ((ShapeTree.mono l order).trans
      ((best _ (otherFits fit i j)).trans (ShapeTree.mono u order))) ok).elim
  | found i u =>
    rw [valid,decide_eq_true_eq] at ok
    have inj : Function.Injective u := fun _ _ t => ok.1 _ _ t
    let w := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    apply solved i (w.trans e)
    intro x y
    exact ⟨fun t => box.1 (u x) (u y) ((ok.2 x y).1.trans t),
      fun t => (ok.2 x y).2.symm.trans (box.2 (u x) (u y) t)⟩
end
end Relative.NineCheck
