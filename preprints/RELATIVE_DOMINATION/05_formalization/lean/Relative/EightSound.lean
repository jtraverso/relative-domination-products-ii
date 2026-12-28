import Relative.Eight
import Relative.TreeSound
namespace Relative.Eight
open ShapeTree Finset Saturation Three
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

/-- The residual graphs concern real incidences only. No exterior library is fixed. -/
def Listed (F : Frame X) (x : X) :=
  ∃ (e : V ≃ T F x) (k : Fin 6), entries F e = graph k.val

theorem off (h : Saturated F) (a : isolated F = {x}) (z : K F x = ∅)
    (e : V ≃ T F x) (best : ∀ f : V ≃ T F x, Score (entries F f) order ≤ Score (entries F e) order)
    (n : ¬ Listed F x) (k : ℕ) (L H : M 8) (b : Box F e L H)
    (ok : extra k L H = true) : Target F (T F x) := by
  exfalso
  unfold extra at ok
  split at ok
  next low =>
    rw [decide_eq_true_eq] at ok
    let i : V := ⟨k,low⟩
    have ne := (mem_filter.mp (e i).property).2.1
    have eq : F.1 (e i).val = {(e i).val} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (h.1.1 _))
      intro y m
      have d : y ≠ x := by
        rintro rfl
        have g := h.1.2.1 _ _ m
        rw [iso _ (show y ∈ isolated F by rw [a];simp)] at g
        exact ne (mem_singleton.mp g)
      have t : y ∈ T F x := mem_filter.mpr ⟨mem_univ _,d,by simp [z]⟩
      obtain ⟨j,rfl⟩ := allRows e y t
      have w : j = i := ok j (b.upper _ _ m)
      rw [w];simp
    have g : (e i).val ∈ isolated F := mem_filter.mpr ⟨mem_univ _,eq⟩
    rw [a] at g
    exact ne (mem_singleton.mp g)
  next high =>
    split at ok
    next mid =>
      rw [decide_eq_true_eq] at ok
      apply n
      refine ⟨e,⟨k-8,by omega⟩,?_⟩
      funext i j
      change entries F e i j = graph (k-8) i j
      apply Bool.eq_iff_iff.mpr
      rw [entries,decide_eq_true_eq]
      exact ⟨fun m => (ok i j).2.symm.trans (b.upper _ _ m),
        fun m => b.lower _ _ ((ok i j).1.trans m)⟩
    next =>
      rw [decide_eq_true_eq] at ok
      have inj : Function.Injective (perm (k-14)) := fun _ _ t => ok.1 _ _ t
      let g := Equiv.ofBijective (perm (k-14))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
      have le : Bound (relabel L (perm (k-14))) (entries F (g.trans e)) :=
        fun _ _ m => decide_eq_true (b.lower _ _ m)
      have up : Bound (entries F e) H := fun _ _ m => b.upper _ _ (of_decide_eq_true m)
      exact (Nat.not_lt_of_le ((mono le order).trans ((best _).trans (mono up order))) ok.2).elim

theorem discharge (h : Saturated F) (sp : Sparse F) (a : isolated F = {x})
    (z : K F x = ∅) (r : Rank F.2 3 (fun y => y ∈ T F x)) (size : (T F x).card = 8)
    (n : ¬ Listed F x) (tree : Tree 8) (ok : verify extra order Initial Any tree = true) :
    (sys F h.1).Bound 4 := by
  letI : Fintype (V ≃ T F x) := Fintype.ofInjective
    (fun f : V ≃ T F x => (f : V → T F x)) (fun _ _ eq => Equiv.ext (congrFun eq))
  obtain ⟨f,_,b⟩ := exists_max_image univ
    (fun g : V ≃ T F x => Score (entries F g) order)
    ⟨(equivFinOfCardEq size).symm,mem_univ _⟩
  have mx (g) := b g (mem_univ _)
  refine separateTail (x := x) h (sound h sp f r order mx extra (off h a z f mx n)
    tree ?_ ok)
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i j m
  have q : i = j := beq_iff_eq.mp m
  subst j
  exact h.1.1 _
end
end Relative.Eight
