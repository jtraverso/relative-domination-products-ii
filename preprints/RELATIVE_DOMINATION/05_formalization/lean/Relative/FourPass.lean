import Relative.FourSound
namespace Relative.Four
open Finset
open scoped Classical
noncomputable section
variable {Y : Type} (g : Y → X → Prop)
variable {a b : Node Y}

theorem choice (k : Kind g a) (n : Finset C) :
    pick a n ∈ O a ∧ pick a n ∈ (table g).need a ∧
    3 ∈ (table g).free a ∧
    ((pick a n = 0 ∧ 1 ∈ (table g).free a ∧ 5 ∉ a.1) ∨
     (pick a n = 1 ∧ 0 ∈ (table g).free a ∧ 2 ∉ a.1 ∧ 7 ∉ a.1)) := by
  rcases k with ⟨o,t,f,p,r⟩|⟨o,t,f,p,r,s⟩
  · rw [pick,if_pos o]
    exact ⟨o,t,p,.inl ⟨rfl,f,r⟩⟩
  · have z : 0 ∉ O a := fun m => (mem_sdiff.mp f).2 (mem_union_left _ m)
    rw [pick,if_neg z]
    exact ⟨o,t,p,.inr ⟨rfl,f,r,s⟩⟩

theorem pair (ka : Kind g a) (kb : Kind g b)
    (off : ∀ c ∈ O a, c ∉ (table g).free b) :
    1 < ((table g).free a ∩ (table g).free b).card := by
  rcases ka with ⟨o,_,f,p,_⟩|⟨o,_,f,p,_⟩ <;>
    rcases kb with ⟨_,_,d,q,_⟩|⟨_,_,d,q,_⟩
  · exact one_lt_card.mpr ⟨1,mem_inter.mpr ⟨f,d⟩,3,mem_inter.mpr ⟨p,q⟩,by decide⟩
  · exact (off _ o d).elim
  · exact (off _ o d).elim
  · exact one_lt_card.mpr ⟨0,mem_inter.mpr ⟨f,d⟩,3,mem_inter.mpr ⟨p,q⟩,by decide⟩

theorem donor (safe : Light g) {t : Finset C} {c : C} (h : (table g).pool b t c a) :
    3 ∉ fill b t ∧
      ((c = 0 ∧ 1 ∉ fill b t ∧ 5 ∉ a.1) ∨
       (c = 1 ∧ 0 ∉ fill b t ∧ 2 ∉ a.1 ∧ 7 ∉ a.1)) := by
  obtain ⟨v,e,_,avoid,_,n,_,_,pickEq⟩ := h
  obtain ⟨_,_,z,k⟩ := choice g ((sound g safe v).2.1 e) n
  change pick a n = c at pickEq
  rw [pickEq] at k
  refine ⟨avoid _ z,?_⟩
  rcases k with ⟨r,l,m⟩|⟨r,l,m⟩
  · exact .inl ⟨r,avoid _ l,m⟩
  · exact .inr ⟨r,avoid _ l,m⟩

theorem receiver (safe : Light g) (v : (table g).valid b) (t : Finset C)
    (sub : t ⊆ (table g).free b) (wt : (O b).card + t.card ≤ weightOf b) :
    O b ⊆ fill b t ∧ t ⊆ fill b t ∧ (fill b t).card ≤ weightOf b ∧
      ∀ c, c ∉ fill b t → (¬ ∃ a, (table g).pool b t c a) ∨
        ∃ x, col x = c ∧ ¬ (table g).hor b x ∧ ∀ a, (table g).pool b t c a → x ∉ a.1 := by
  have dis : Disjoint (O b) t := disjoint_left.mpr fun _ o m =>
    (mem_sdiff.mp (sub m)).2 (mem_union_left _ o)
  have num := card_union_of_disjoint dis
  by_cases spare : (O b).card + t.card < weightOf b
  · have eq : fill b t = insert 3 (O b ∪ t) := if_pos spare
    rw [eq]
    refine ⟨fun _ m => mem_insert_of_mem (mem_union_left _ m),
      fun _ m => mem_insert_of_mem (mem_union_right _ m),
      (card_insert_le ..).trans (by omega),?_⟩
    intro c _
    left
    rintro ⟨a,h⟩
    exact (donor g safe h).1 (by rw [eq];simp)
  have eq : fill b t = O b ∪ t := if_neg spare
  have card : (fill b t).card = weightOf b := by rw [eq,num];omega
  refine ⟨by rw [eq];exact subset_union_left,by rw [eq];exact subset_union_right,card.le,?_⟩
  intro c outside
  by_cases live : ∃ a, (table g).pool b t c a
  · right
    obtain ⟨a,h⟩ := live
    obtain ⟨z,k⟩ := donor g safe h
    have only : fill b t ⊆ {2} := by
      intro x m
      have dx : x ≠ 3 := fun e => z (e ▸ m)
      have dc : x ≠ c := fun e => outside (e ▸ m)
      rw [mem_singleton]
      rcases k with ⟨r,l,_⟩|⟨r,l,_⟩
      · have d : x ≠ 1 := fun e => l (e ▸ m)
        exact (show ∀ u : C, u ≠ 3 → u ≠ 0 → u ≠ 1 → u = 2 by decide +kernel) x dx (r ▸ dc) d
      · have d : x ≠ 0 := fun e => l (e ▸ m)
        exact (show ∀ u : C, u ≠ 3 → u ≠ 0 → u ≠ 1 → u = 2 by decide +kernel) x dx d (r ▸ dc)
    have le : weightOf b ≤ 1 := by
      rw [← card]
      exact (card_le_card only).trans_eq (card_singleton _)
    have enough : weightOf b = 0 ∨ 2 ∈ O b ∨ 2 ∈ (table g).free b := by
      by_cases zero : weightOf b = 0
      · exact .inl zero
      obtain ⟨x,m⟩ := card_pos.mp (show 0 < (fill b t).card by omega)
      have r := mem_singleton.mp (only m)
      subst x
      rw [eq] at m
      exact .inr ((mem_union.mp m).imp id (fun p => sub p))
    obtain ⟨first,second⟩ := (sound g safe v).2.2 le enough
    rcases k with ⟨rfl,_⟩|⟨rfl,_⟩
    · refine ⟨5,by decide,first,?_⟩
      intro u t'
      rcases (donor g safe t').2 with ⟨_,_,r⟩|⟨d,_⟩
      · exact r
      · contradiction
    · have absent : ∀ u, (table g).pool b t 1 u → 2 ∉ u.1 ∧ 7 ∉ u.1 := by
        intro u t'
        rcases (donor g safe t').2 with ⟨d,_⟩|⟨_,_,r⟩
        · contradiction
        · exact r
      by_cases f : (table g).hor b 2
      · exact ⟨7,by decide,fun j => second ⟨f,j⟩,fun _ m => (absent _ m).2⟩
      · exact ⟨2,by decide,f,fun _ m => (absent _ m).1⟩
  · exact .inl live

theorem pass (safe : Light g) : (table g).Pass := by
  constructor
  · exact fun _ v _ => (sound g safe v).1
  · intro a v e n h
    obtain ⟨o,p,_⟩ := choice g ((sound g safe v).2.1 e) n
    exact ⟨o,h.1 p⟩
  · intro a b va vb ea eb _ off _
    exact pair g ((sound g safe va).2.1 ea) ((sound g safe vb).2.1 eb) off
  · exact fun _ v => receiver g safe v

theorem fourLight (safe : Light g) : (sys g).Bound 4 :=
  fun D h => (sys g).universal col pick fill (pass g safe) D h
end
end Relative.Four
