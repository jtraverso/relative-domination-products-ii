import Relative.SixCase
import Relative.SeparateTail

namespace Relative.SixCase
open Finset Three Saturation
open scoped Classical
noncomputable section

theorem values (x : V) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  decide +revert

theorem classify (P : Matrix) (symm : ∀ i j, P i j = P j i) (diag : ∀ i, P i i = true)
    (base : P 0 1 = true ∧ P 0 2 = true ∧ P 0 3 = false ∧ P 0 4 = false ∧ P 0 5 = false)
    (a : ∀ i j, ¬ ∀ z, P i z = true ∨ P j z = true)
    (b : ∀ i j k, ¬ ∀ z, P i z = true ∨ z = j ∨ z = k) :
    ∃ c, Shape P c := by
  have eq : mat (P 1 2) (P 1 3) (P 1 4) (P 1 5) (P 2 3) (P 2 4) (P 2 5)
      (P 3 4) (P 3 5) (P 4 5) = P := by
    obtain ⟨e,f,g,h,t⟩ := base
    funext i j
    rcases values i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases values j with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact (diag _).symm | exact symm _ _ |
        exact e.symm | exact f.symm | exact g.symm | exact h.symm | exact t.symm |
        exact e.symm.trans (symm 0 1) | exact f.symm.trans (symm 0 2) |
        exact g.symm.trans (symm 0 3) | exact h.symm.trans (symm 0 4) |
        exact t.symm.trans (symm 0 5)
  have w := verify (P 1 2) (P 1 3) (P 1 4) (P 1 5) (P 2 3) (P 2 4) (P 2 5)
      (P 3 4) (P 3 5) (P 4 5)
  rw [eq] at w
  generalize proofFor _ _ _ _ _ _ _ _ _ _ = d at w
  cases d with
  | join i j => exact (a i j (of_decide_eq_true w)).elim
  | big i j k => exact (b i j k (of_decide_eq_true w)).elim
  | colors c => exact ⟨c,of_decide_eq_true w⟩

variable {X : Type} {F : Frame X} {U : Finset X}
theorem number (s : U.card = 6) {S : Finset X} (m : S ⊆ U) (t : S.card = 3)
    {x} (u : x ∈ S) :
    ∃ e : V ≃ U, (e 0).val = x ∧ (e 1).val ∈ S ∧ (e 2).val ∈ S ∧
      (e 3).val ∉ S ∧ (e 4).val ∉ S ∧ (e 5).val ∉ S := by
  have l := card_erase_add_one u
  obtain ⟨y,z,_,p⟩ := card_eq_two.mp (show (S.erase x).card = 2 by omega)
  have v : S = {x,y,z} := by rw [← p,insert_erase u]
  have c := card_sdiff_add_card_eq_card m
  obtain ⟨i,j,k,_,_,_,r⟩ := card_eq_three.mp (show (U \ S).card = 3 by omega)
  let f := vec x y z i j k
  have mi : i ∈ U \ S := by simp [r]
  have mj : j ∈ U \ S := by simp [r]
  have mk : k ∈ U \ S := by simp [r]
  have my : y ∈ S := by simp [v]
  have mz : z ∈ S := by simp [v]
  have good (a : V) : f a ∈ U := by
    rcases values a with rfl|rfl|rfl|rfl|rfl|rfl
    · exact m u
    · exact m my
    · exact m mz
    · exact (mem_sdiff.mp mi).1
    · exact (mem_sdiff.mp mj).1
    exact (mem_sdiff.mp mk).1
  let g (a : V) : U := ⟨f a,good a⟩
  have sur : Function.Surjective g := by
    rintro ⟨a,b⟩
    by_cases d : a ∈ S
    · rw [v] at d
      simp only [mem_insert,mem_singleton] at d
      rcases d with rfl|rfl|rfl
      · exact ⟨0,Subtype.ext rfl⟩
      · exact ⟨1,Subtype.ext rfl⟩
      exact ⟨2,Subtype.ext rfl⟩
    have j' := mem_sdiff.mpr ⟨b,d⟩
    rw [r] at j'
    simp only [mem_insert,mem_singleton] at j'
    rcases j' with rfl|rfl|rfl
    · exact ⟨3,Subtype.ext rfl⟩
    · exact ⟨4,Subtype.ext rfl⟩
    exact ⟨5,Subtype.ext rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card g).mpr ⟨sur,by simp [s,V]⟩
  exact ⟨Equiv.ofBijective g bij,rfl,my,mz,(mem_sdiff.mp mi).2,(mem_sdiff.mp mj).2,
    (mem_sdiff.mp mk).2⟩

theorem realize (h : Valid F) (pair : ∀ i ∈ U, ∀ j ∈ U, ({i,j} : Finset X) ∈ F.2)
    (e : V ≃ U) (P : Matrix) (eq : ∀ i j, P i j = true ↔ (e j).val ∈ F.1 (e i).val)
    (c : V → C) (g : Shape P c) : ∃ c', Pattern F U c' := by
  let f (x : X) := if m : x ∈ U then c (e.symm ⟨x,m⟩) else 0
  have atE (i) : f (e i).val = c i := by simp [f,(e i).property]
  have all (x) (m : x ∈ U) : ∃ i, (e i).val = x := ⟨e.symm ⟨x,m⟩,by simp⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro k
    rcases g.1 k with ⟨i,a⟩|⟨i,j,a⟩
    · refine ⟨_,h.2.2.1 (e i).val,?_⟩
      intro x m
      obtain ⟨y,rfl⟩ := all x m
      rw [atE];exact fun q => (eq i y).mp (a y q)
    refine ⟨_,pair _ (e i).property _ (e j).property,?_⟩
    intro x m
    obtain ⟨y,rfl⟩ := all x m
    rw [atE]
    intro t
    rcases a y t with rfl|rfl <;> simp
  · intro x m k
    obtain ⟨i,rfl⟩ := all x m
    rw [atE]
    intro a
    obtain ⟨y,b,d⟩ := g.2.1 i k a
    exact ⟨_,(e y).property,(atE y).trans b,by rw [← eq,d];decide⟩
  · intro x m z t
    obtain ⟨i,rfl⟩ := all x m
    obtain ⟨j,rfl⟩ := all z t
    rw [atE,atE]
    intro a
    obtain ⟨y,b,d,p,q⟩ := g.2.2.1 i j a
    refine ⟨_,(e y).property,?_,?_,?_,?_⟩
    · rwa [atE]
    · rwa [atE]
    · rw [← eq,p];decide
    rw [← eq,q];decide
  · intro k
    obtain ⟨i,a,b⟩ := g.2.2.2 k
    refine ⟨_,(e i).property,(atE i).trans a,?_⟩
    rcases b with b|b
    · left;intro x m
      obtain ⟨y,rfl⟩ := all x m
      rw [atE,← eq];exact b y
    right;intro x m
    obtain ⟨y,rfl⟩ := all x m
    rw [atE,← eq];exact b y

theorem six (h : Valid F) (pair : ∀ i ∈ U, ∀ j ∈ U, ({i,j} : Finset X) ∈ F.2)
    (rank : Rank F.2 3 (fun z => z ∈ U)) (size : U.card = 6)
    {x} (m : x ∈ U) (big : 3 ≤ (F.1 x ∩ U).card) : ∃ c, Pattern F U c := by
  have no (s t : Finset X) (a : s ∈ F.2) (b : t ∈ F.2)
      (ok : ∀ z ∈ U, z ∈ s ∨ z ∈ t) : False := by
    have d := rank {s,t} (insert_subset a (singleton_subset_iff.mpr b)) (by
      intro z p
      rcases ok z p with u|u
      · exact ⟨_,mem_insert_self ..,u⟩
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),u⟩)
    exact absurd (d.trans card_le_two) (by decide)
  have d := card_sdiff_add_card_inter U (F.1 x)
  rw [inter_comm] at d
  have eqn : (F.1 x ∩ U).card = 3 := by
    by_contra f
    have sub : U \ F.1 x ⊆ U := sdiff_subset
    obtain ⟨V',a,b,c⟩ := exists_subsuperset_card_eq sub
      (show (U \ F.1 x).card ≤ 2 by omega) (show 2 ≤ U.card by omega)
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp c
    apply no _ _ (h.2.2.1 x) (pair i (b (mem_insert_self ..)) j (b (by simp)))
    intro z t
    exact or_iff_not_imp_left.mpr fun q => a (mem_sdiff.mpr ⟨t,q⟩)
  obtain ⟨e,ex,u,v,o,p,q⟩ := number size inter_subset_right eqn (mem_inter.mpr ⟨h.1 x,m⟩)
  let P : Matrix := fun i j => decide ((e j).val ∈ F.1 (e i).val)
  have eq (i j) : P i j = true ↔ (e j).val ∈ F.1 (e i).val := decide_eq_true_iff
  have sym (i j) : P i j = P j i := by
    have l : ((e j).val ∈ F.1 (e i).val) = ((e i).val ∈ F.1 (e j).val) :=
      propext ⟨h.2.1 _ _,h.2.1 _ _⟩
    simp [P,l]
  have base (i) (n : (e i).val ∉ F.1 x ∩ U) : P 0 i = false := by
    have l : (e i).val ∉ F.1 x := fun s => n (mem_inter.mpr ⟨s,(e i).property⟩)
    simp [P,ex,l]
  obtain ⟨c,w⟩ := classify P sym (fun i => (eq i i).mpr (h.1 _))
    ⟨(eq _ _).mpr (ex.symm ▸ (mem_inter.mp u).1),
     (eq _ _).mpr (ex.symm ▸ (mem_inter.mp v).1),base 3 o,base 4 p,base 5 q⟩ (by
      intro i j z
      apply no _ _ (h.2.2.1 (e i).val) (h.2.2.1 (e j).val)
      intro y t
      obtain ⟨a,r⟩ := e.surjective ⟨y,t⟩
      have g := (z a).imp (eq _ _).mp (eq _ _).mp
      rw [r] at g
      exact g) (by
      intro i j k z
      apply no _ _ (h.2.2.1 (e i).val) (pair _ (e j).property _ (e k).property)
      intro y t
      obtain ⟨a,r⟩ := e.surjective ⟨y,t⟩
      have l : y = (e a).val := (congrArg Subtype.val r).symm
      rw [l]
      rcases z a with a'|rfl|rfl
      · exact .inl ((eq _ _).mp a')
      · simp
      simp)
  exact realize h pair e P eq c w

theorem tailSix [Fintype X] (h : Saturated F) (n : Sparse F) {x} (m : x ∈ isolated F)
    (r : Rank F.2 3 (fun z => z ∈ T F x)) (size : (T F x).card ≤ 6) :
    (sys F h.1).Bound 4 := by
  by_cases t : (T F x).card ≤ 5
  · exact shortTail h n m r t
  by_cases b : ∀ y ∈ T F x, (F.1 y ∩ T F x).card ≤ 2
  · exact pairable h n m r size b
  push Not at b
  obtain ⟨y,a,l⟩ := b
  obtain ⟨_,p⟩ := six h.1 (fun _ i _ j => bluePairs h n i j) r (by omega) a l
  exact Three.transfer h r p
end
end Relative.SixCase
