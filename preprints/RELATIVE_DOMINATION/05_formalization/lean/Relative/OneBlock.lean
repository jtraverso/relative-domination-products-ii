import Relative.PrivateRows
namespace Relative.OneBlock
open Finset Saturation Absorb
open scoped Classical
noncomputable section

variable {H C : Type} [Fintype H] [Fintype C] [DecidableEq C]

/-- A single distinguished color may compete with complete blocks.
First use stationary neighbors, then a maximal independent set of donors. -/
theorem recolor (J : SimpleGraph H) (R : Finset H) (b : C) (P O : H → Finset C)
    (cost : H → ℕ) (le : ∀ v, (P v).card ≤ cost v)
    (keep : ∀ v k, k ≠ b → k ∈ O v → k ∈ P v)
    (ordinary : ∀ v ∈ R, ∀ k, k ∉ P v → ∃ u, J.Adj v u ∧ k ∈ O u)
    (pair : ∀ u, b ∈ O u → b ∉ P u → ∀ v, b ∈ O v → b ∉ P v → J.Adj u v →
      ∃ k ∈ P u, k ∉ O u ∧ k ∈ P v)
    (watch : ∀ v ∈ R, b ∉ P v → b ∉ O v →
      ∃ u, J.Adj v u ∧ b ∈ O u ∧ (b ∈ P u ∨ ∃ k ∈ P u, k ∉ O u ∧ k ∈ P v)) :
    Fintype.card C * gamma (closed J) R ≤ ∑ v, cost v := by
  let bad (u) := b ∈ O u ∧ b ∉ P u
  let can (u v) := ∃ k ∈ P u, k ∉ O u ∧ k ∈ P v
  let early (u) := ∃ v, J.Adj u v ∧ ¬ bad v ∧ can u v
  let B := univ.filter fun u => bad u ∧ ¬ early u
  obtain ⟨I,s,ind,dom⟩ := Binary.independent J B
  have late (u) (t : u ∈ I) := (mem_filter.mp (s t)).2
  let switch (u) := bad u ∧ u ∉ I
  have moves (u) (t : switch u) : ∃ v, J.Adj u v ∧ ¬ switch v ∧ can u v := by
    by_cases q : early u
    · obtain ⟨v,e,g,w⟩ := q
      exact ⟨v,e,fun m => g m.1,w⟩
    obtain ⟨v,a,d⟩ := dom u (mem_filter.mpr ⟨mem_univ _,t.1,q⟩)
    have f := (late v a).1
    have j := J.symm (d.resolve_left (fun h => t.2 (h ▸ a)))
    exact ⟨v,j,fun m => m.2 a,
      pair _ t.1.1 t.1.2 _ f.1 f.2 j⟩
  have move (u) (t : switch u) : ∃ k ∈ P u, k ∉ O u ∧
      ∃ v, J.Adj u v ∧ ¬ switch v ∧ k ∈ P v := by
    obtain ⟨v,e,d,k,p,q,r⟩ := moves u t
    exact ⟨k,p,q,v,e,d,r⟩
  let Q (u) := if t : switch u then insert b ((P u).erase (move u t).choose) else P u
  have same u (t : ¬switch u) : Q u = P u := dif_neg t
  have paid u : (Q u).card ≤ cost u := by
    by_cases t : switch u
    · unfold Q
      rw [dif_pos t]
      exact (card_insert_le ..).trans ((card_erase_add_one (move u t).choose_spec.1).le.trans (le u))
    rw [same u t];exact le u
  have central u (t : b ∈ O u) (m : u ∉ I) : b ∈ Q u := by
    by_cases q : switch u
    · unfold Q;rw [dif_pos q];exact mem_insert_self ..
    rw [same u q]
    exact of_not_not (fun f => q ⟨⟨t,f⟩,m⟩)
  refine (countPalettes R Q ?_).trans (monoSum fun v _ => paid v)
  intro k v a
  by_cases p : k ∈ P v
  · by_cases d : switch v
    · by_cases e : k = (move v d).choose
      · obtain ⟨u,r,t,f⟩ := (move v d).choose_spec.2.2
        exact ⟨u,by rw [same u t,e];exact f,.inr (J.symm r)⟩
      exact ⟨v,by unfold Q;rw [dif_pos d];exact mem_insert_of_mem (mem_erase.mpr ⟨e,p⟩),self _ _⟩
    exact ⟨v,by rw [same v d];exact p,self _ _⟩
  by_cases z : k = b
  · subst k
    by_cases l : b ∈ O v
    · by_cases h : v ∈ I
      · obtain ⟨u,e,t⟩ := ordinary v a b p
        exact ⟨u,central _ t (fun d => ind _ h _ d e),.inr (J.symm e)⟩
      exact ⟨v,central _ l h,self _ _⟩
    obtain ⟨u,e,t,f⟩ := watch v a p l
    refine ⟨u,central _ t ?_,.inr (J.symm e)⟩
    intro m
    obtain ⟨d,q⟩ := late u m
    exact q ⟨v,J.symm e,fun s' => l s'.1,f.resolve_left d.2⟩
  obtain ⟨u,e,t⟩ := ordinary v a k p
  have r := keep u k z t
  refine ⟨u,?_,.inr (J.symm e)⟩
  by_cases m : switch u
  · unfold Q;rw [dif_pos m]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun g => (move u m).choose_spec.2.1 (g ▸ t),r⟩)
  rw [same u m];exact r
end
end Relative.OneBlock
