import Relative.Physical
import Relative.Residual
namespace Relative.Saturation
open Finset Physical
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X}

def Sparse (F : Frame X) := ∀ I : Finset X, I.card = 3 → ¬ Pack F.2 I

omit [Fintype X] in
theorem packed (h : Valid F) (m : ¬ Sparse F) : (sys F h).Bound 4 := by
  unfold Sparse at m
  push Not at m
  obtain ⟨I,e,a⟩ := m
  have t := packing (F := F) h.1 h.2.1 h.2.2.1 (by rw [e];exact h.2.2.2) a
  rw [e] at t
  exact t

theorem small (h : Saturated F) (n : Sparse F) {s} (a : s ∈ F.2) :
    s.card + 4 ≤ Fintype.card X := by
  let U := univ \ s
  have size : U.card + s.card = Fintype.card X :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  by_contra! f
  have l : U.card ≤ 3 := by omega
  have r := (memberIff h s).mp a
  have sub (W : Finset X) : W.image F.1 ⊆ F.2 := by
    intro b m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact h.1.2.2.1 x
  have d := (r _ (sub U) (fun x t => ⟨_,mem_image_of_mem F.1
    (show x ∈ U from mem_sdiff.mpr ⟨mem_univ _,t⟩),h.1.1 x⟩)).trans card_image_le
  apply n U (le_antisymm l d)
  intro b m
  have v := r (insert b ((U \ b).image F.1)) (insert_subset m (sub _)) (by
    intro x t
    by_cases k : x ∈ b
    · exact ⟨_,mem_insert_self ..,k⟩
    have u : x ∈ U \ b := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,t⟩,k⟩
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ u),h.1.1 x⟩)
  have w := v.trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
  have q := card_sdiff_add_card_inter U b
  rw [inter_comm] at q
  omega

theorem bluePairs (h : Saturated F) (n : Sparse F) {x y z}
    (m : y ∈ T F x) (t : z ∈ T F x) : ({y,z} : Finset X) ∈ F.2 := by
  by_contra f
  have ne : y ≠ z := by rintro rfl; exact f (by simpa using singles h y)
  have a := (mem_filter.mp m).2.1
  have b := (mem_filter.mp t).2.1
  apply n {x,y,z} (by simp [a.symm,b.symm,ne])
  intro s u
  have o : ¬ (y ∈ s ∧ z ∈ s) :=
    fun e => f (down h u (insert_subset e.1 (singleton_subset_iff.mpr e.2)))
  by_cases r : x ∈ s
  · have d := disjoint_left.mp (avoids h u r)
    have l : y ∉ s := fun e => d e m
    have k : z ∉ s := fun e => d e t
    rw [inter_comm]
    simp [r,l,k]
  by_cases p : y ∈ s
  · have q : z ∉ s := fun e => o ⟨p,e⟩
    rw [inter_comm]
    simp [r,p,q]
  rw [inter_comm]
  by_cases q : z ∈ s <;> simp [r,p,q]

theorem threeBlue (h : Saturated F) (n : Sparse F) (x : X)
    (r : Rank F.2 2 (fun z => z ∈ T F x)) : 3 ≤ (T F x).card := by
  by_contra! l
  have m : T F x ∈ F.2 := by
    by_cases d : (T F x).card = 2
    · obtain ⟨y,z,_,e⟩ := card_eq_two.mp d
      exact e.symm ▸ (show ({y,z} : Finset X) ∈ F.2 from
        bluePairs (x := x) h n (by rw [e];simp) (by rw [e];simp))
    rcases (show (T F x).card = 0 ∨ (T F x).card = 1 by omega) with z|z
    · rw [card_eq_zero.mp z]
      exact down h (singles h x) (empty_subset _)
    obtain ⟨y,e⟩ := card_eq_one.mp z
    rw [e];exact singles h y
  have t := r {T F x} (singleton_subset_iff.mpr m) fun _ q => ⟨_,mem_singleton_self _,q⟩
  simp at t

theorem splitSize (F : Frame X) (x : X) :
    (T F x).card + (K F x).card + 1 = Fintype.card X := by
  let U := univ.erase x
  have s : K F x ⊆ U := fun y a => mem_erase.mpr ⟨(mem_filter.mp a).2.1,mem_univ _⟩
  have e : T F x = U \ K F x := by ext; simp [T,U]
  rw [e,card_sdiff_add_card_eq_card s,card_erase_add_one (mem_univ _),card_univ]
