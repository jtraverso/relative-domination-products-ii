import Relative.FreeEdge
namespace Relative.FreeFive
open Finset
open scoped Classical
noncomputable section
variable {Y : Type} {g : Y → X → Prop} {a b : Node Y} {t : Finset C} {c : C}

theorem room (s : Safe g) (u : (table g).pool b t c a) (out : c ∉ fill g b t) :
    (fill g b t).card + a.2.card < 4 := by
  obtain ⟨va,ex,_,avoid,_,n,ad,_,pk⟩ := u
  have atO : c ∈ O a := by
    rw [← pk]
    exact (choice ((sound g s va).2 ex) n ad).1
  have dis : Disjoint (insert c (fill g b t)) ((table g).free a) := by
    apply disjoint_left.mpr
    intro x f d
    rcases mem_insert.mp f with rfl|h
    · exact (mem_sdiff.mp d).2 (mem_union_left _ atO)
    exact avoid _ d h
  have l := (card_union_of_disjoint dis).symm.trans_le (card_le_univ _)
  rw [card_insert_of_notMem out,show Fintype.card C = 5 by rfl] at l
  change a.1.card + a.2.card < (O a).card + ((table g).free a).card at ex
  have h : (O a).card ≤ a.1.card := card_image_le
  omega

theorem zeroDonor (s : Safe g) (u : (table g).pool b t 0 a) :
    (a.1 = {7,0} ∧ ¬ offD t (fill g b t)) ∨ (a.1 = {8,1} ∧ ¬ offE t (fill g b t)) := by
  obtain ⟨v,ex,_,avoid,nt,n,_,_,pk⟩ := u
  have k := (sound g s v).2 ex
  change pick a n = 0 at pk
  unfold pick at pk
  split at pk
  next m =>
    rcases tightCases k m.1.1 m.1.2.1 with ⟨eq,f⟩|⟨eq,f⟩|⟨eq,_⟩|⟨eq,_⟩
    · left
      refine ⟨eq,?_⟩
      rcases k.2.2.1 with ⟨_,_,p⟩|⟨r,_,_⟩
      · exact fun d => d.elim (avoid 1 f) (fun q => q.elim (avoid 4 p)
          (nt 3 (present (show (7:X) ∈ a.1 by rw [eq];decide))))
      simp [eq] at r
    · right
      refine ⟨eq,?_⟩
      rcases k.2.2.1 with ⟨r,_,_⟩|⟨_,_,p⟩
      · simp [eq] at r
      exact fun d => d.elim (avoid 2 f) (fun q => q.elim (avoid 3 p)
        (nt 4 (present (show (8:X) ∈ a.1 by rw [eq];decide))))
    all_goals have h := m.1.2.2; rw [eq] at h; exfalso; revert h; decide
  split at pk <;> contradiction

theorem twinDonor (s : Safe g) (u : (table g).pool b t c a) (out : c ∉ fill g b t)
    (nz : c ≠ 0) :
    (3:C) ∉ fill g b t ∧ (4:C) ∉ fill g b t ∧ (c = 3 ∨ c = 4) := by
  obtain ⟨v,ex,_,avoid,_,n,_,_,pk⟩ := u
  have k := (sound g s v).2 ex
  change pick a n = c at pk
  unfold pick at pk
  split at pk
  · exact (nz pk.symm).elim
  rcases k.2.2.1 with ⟨m,_,p⟩|⟨_,_,p⟩
  · rw [if_pos m] at pk
    exact ⟨pk.symm ▸ out,avoid _ p,.inl pk.symm⟩
  have h : (7:X) ∉ a.1 := fun m => (mem_sdiff.mp p).2
    (mem_union_left _ (show 3 ∈ O a from present m))
  rw [if_neg h] at pk
  exact ⟨avoid _ p,pk.symm ▸ out,.inr pk.symm⟩

theorem tightDonor (s : Safe g) (u : (table g).pool b t c a) (out : c ∉ fill g b t)
    (nz : c ≠ 0) (one : b.2.card = 1) (two : 2 ≤ (fill g b t).card)
    (paid : good g b t (fill g b t)) :
    c = 4 ∧ ¬ ((1:C) ∈ fill g b t ∨ 0 ∈ t) ∨
    c = 4 ∧ ¬ ((0:C) ∈ fill g b t ∨ 2 ∈ t) := by
  have l := room s u out
  have ⟨d,e,z⟩ := twinDonor s u out nz
  have k := (sound g s u.1).2 u.2.1
  have lo := k.1
  have w := k.2.1
  have y : weightOf a + b.2.card < 5 := u.2.2.1.1
  have wa : weightOf a = 3 := by omega
  have ea : a.2.card = 1 := by omega
  obtain ⟨_,_,_,avoid,nt,n,_,sub,pk⟩ := u
  change pick a n = c at pk
  have unsw : ¬ (switch a ∧ 0 ∈ n) := by
    intro m
    rw [pick,if_pos m] at pk
    exact nz pk.symm
  have four (eq : 7 ∉ a.1) : c = 4 := by rw [pick,if_neg unsw,if_neg eq] at pk; exact pk.symm
  have must (sw : switch a) (m : 0 ∈ O a) (i : C) (f : i ∈ (table g).free a)
      (hi : i = 1 ∨ i = 2) : False := by
    have no : (0:C) ∉ fill g b t := by
      intro t0
      have le : weightOf b ≤ 2 := paid.2.2.1 ▸ (show (fill g b t).card ≤ 2 by omega)
      have orig := (paid.2.2.2 one le).2 two d e t0
      exact (mem_union.mp orig).elim (fun o => unsw ⟨sw,sub o⟩) (nt 0 m)
    have small : (fill g b t).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro x hx u hu
      have poss : ∀ j x y : C, (j = 1 ∨ j = 2) → x ≠ 0 → x ≠ 3 → x ≠ 4 → x ≠ j →
          y ≠ 0 → y ≠ 3 → y ≠ 4 → y ≠ j → x = y := by
        have all : ∀ z : C, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide +kernel
        intro j x y
        have ax := all x
        have ay := all y
        grind
      exact poss i x u hi (fun h => no (h ▸ hx)) (fun h => d (h ▸ hx))
        (fun h => e (h ▸ hx)) (fun h => avoid i f (h ▸ hx))
        (fun h => no (h ▸ hu)) (fun h => d (h ▸ hu)) (fun h => e (h ▸ hu))
        (fun h => avoid i f (h ▸ hu))
    omega
  rcases tightCases k wa ea with ⟨p,f⟩|⟨p,f⟩|⟨p,f⟩|⟨p,f⟩
  · exact (must ⟨wa,ea,by rw [p];decide⟩ (by unfold O;rw [p];decide) 1 f (.inl rfl)).elim
  · exact (must ⟨wa,ea,by rw [p];decide⟩ (by unfold O;rw [p];decide) 2 f (.inr rfl)).elim
  · exact .inl ⟨four (by rw [p];decide),fun h => h.elim (avoid _ f)
      (nt 0 (by change 0 ∈ O a;unfold O;rw [p];decide))⟩
  exact .inr ⟨four (by rw [p];decide),fun h => h.elim (avoid _ f)
    (nt 2 (by change 2 ∈ O a;unfold O;rw [p];decide))⟩
end
end Relative.FreeFive
