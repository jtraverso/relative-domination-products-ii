import Relative.Small
namespace Relative.Saturation
open Finset Physical
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X}

theorem red (h : Saturated F) {x} {U : Finset X} (m : U ⊆ K F x) (l : U.card ≤ 1) :
    insert x U ∈ F.2 := by
  by_cases a : U.card = 0
  · rw [card_eq_zero.mp a];exact singles h x
  obtain ⟨y,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  exact (mem_filter.mp (m (mem_singleton_self _))).2.2

theorem missingFour (h : Saturated F) (n : Sparse F) {x} {s}
    (m : s ∈ F.2) (u : T F x ⊆ s) : 4 ≤ (K F x \ s).card := by
  let B := K F x \ s
  have left (b) (p : b ∈ F.2) : 2 ≤ (B \ b).card := by
    by_contra! f
    have d := red h (show B \ b ⊆ K F x from
      (sdiff_subset).trans sdiff_subset) (show (B \ b).card ≤ 1 by omega)
    have e := (memberIff h s).mp m {b,insert x (B \ b)}
      (insert_subset p (singleton_subset_iff.mpr d)) (by
        intro z a
        by_cases q : z ∈ b
        · exact ⟨_,mem_insert_self ..,q⟩
        refine ⟨_,mem_insert_of_mem (mem_singleton_self _),?_⟩
        by_cases v : z = x
        · exact mem_insert.mpr (.inl v)
        have k : z ∈ K F x := by
          by_contra w
          exact a (u (mem_filter.mpr ⟨mem_univ _,v,w⟩))
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨k,a⟩,q⟩))
    have t := e.trans (card_insert_le ..)
    simp at t
  have ge : 3 ≤ B.card := by
    by_contra! f
    have g := left {x} (singles h x)
    have e := g.trans (card_le_card sdiff_subset)
    obtain ⟨y,z,w,l⟩ := card_eq_two.mp (show B.card = 2 by omega)
    have r := left {y} (singles h y)
    have h1 := card_sdiff_add_card_inter B {y}
    have h2 : 0 < (B ∩ {y}).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨by rw [l];simp,mem_singleton_self _⟩⟩
    omega
  by_contra! a
  apply n B (by change B.card < 4 at a;omega)
  intro b m'
  have l := left b m'
  have w := card_sdiff_add_card_inter B b
  rw [inter_comm] at w
  change B.card < 4 at a
  omega

theorem fewCritical (h : Saturated F) {x} (l : (K F x).card ≤ 1) :
    Rank F.2 3 (fun z => z ∈ T F x) := by
  have q := (memberIff h _).mp (red h (Subset.refl _) l)
  simpa [T] using q

theorem branch (h : Saturated F) (n : Sparse F) (size : Fintype.card X = 9) (x : X) :
    (T F x = ∅ ∧ (K F x).card = 8) ∨ Rank F.2 3 (fun z => z ∈ T F x) ∨
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 7) := by
  have e := splitSize F x
  by_cases z : T F x = ∅
  · left;rw [z,card_empty] at e;exact ⟨z,by omega⟩
  right
  by_cases r : Rank F.2 3 (fun z => z ∈ T F x)
  · exact .inl r
  have low : 2 ≤ (K F x).card := by
    by_contra! f
    exact r (fewCritical h (by omega))
  have fail := r
  unfold Rank at fail
  push Not at fail
  obtain ⟨S,a,c,b⟩ := fail
  by_cases t : Rank F.2 2 (fun z => z ∈ T F x)
  · have l := threeBlue h n x t
    have j := t _ a c
    exact .inr (.inl ⟨⟨t,S,a,by omega,c⟩,low,by omega⟩)
  obtain ⟨y,p⟩ := nonempty_iff_ne_empty.mpr z
  have g := card_pos.mpr (show (T F x).Nonempty from ⟨y,p⟩)
  have one : Rank F.2 1 (fun z => z ∈ T F x) := by
    intro U _ cov
    obtain ⟨s,v,_⟩ := cov y p
    exact card_pos.mpr ⟨s,v⟩
  unfold Rank at t
  push Not at t
  obtain ⟨U,q,d,f⟩ := t
  have l := one _ q d
  have w : U.card = 1 := by omega
  obtain ⟨s,rfl⟩ := card_eq_one.mp w
  have j : T F x ⊆ s := by
    intro i m
    obtain ⟨a,r,t'⟩ := d i m
    rwa [mem_singleton.mp r] at t'
  have o := (missingFour h n (singleton_subset_iff.mp q) j).trans (card_le_card sdiff_subset)
  exact .inr (.inr ⟨⟨one,_,q,w,d⟩,o,by omega⟩)
end
end Relative.Saturation
