import Relative.Types
namespace Relative.Chip
open Bits Finset
variable {m : ℕ} (P : Config m)

/-- A context can lose a color only if some donor avoids all its missing colors. -/
def can (t : Finset C) (d : Sig) : Prop :=
  ∀ c ∈ t, c ∉ S 5 d.o ∧ c ∉ S 5 d.f
instance (t : Finset C) (d : Sig) : Decidable (can t d) := by unfold can;infer_instance

def riskW (t : Finset C) (c : C) :=
  outside 11 (n m) P.guard (fun x =>
    if P.color x = c then neg (n m) (hor P x) else 0) &&&
  anyW P.data (fun d => if d.c = c ∧ can t d then
    outside 5 (n m) d.f (occ P) &&&
    neg (n m) (inside 11 (n m) d.h (flag m) &&&
      outside 11 (n m) d.r (fun x => neg (n m) (hor P x))) else 0)

def initialW (t : Finset C) (c : C) := if c ∈ t then full (n m) else occ P c
def paidW (t : Finset C) (c : C) := initialW P t c ||| riskW P t c

def capacityW (t : Finset C) :=
  if ∃ d ∈ P.data, can t d then
    neg (n m) (anyW allC fun c => if c ∈ t then neg (n m) (freeW P c) else 0) &&&
    neg (n m) (more (n m) (allC.map (initialW P t)) (cost m) 0) &&&
    more (n m) (allC.map (paidW P t)) (cost m) 0
  else 0

def contexts := allC.sublists.map List.toFinset
theorem complete (t : Finset C) : t ∈ contexts := by
  refine List.mem_map.mpr ⟨allC.filter (fun x => decide (x ∈ t)),?_,?_⟩
  · rw [List.mem_sublists];exact List.filter_sublist
  · ext x; simp [allC]

def over := anyW contexts (capacityW P)

open scoped Classical
noncomputable section
def Risk (a : Node m) (t : Finset C) (c : C) : Prop :=
  (∀ x ∈ S 11 P.guard, P.color x = c → H P a x) ∧
  ∃ d ∈ P.data, d.c = c ∧ can t d ∧ (∀ z ∈ S 5 d.f, z ∉ O P a) ∧
    ¬ (a.1 ⊆ S 11 d.h ∧ ∀ x ∈ S 11 d.r, H P a x)
def fill (a : Node m) (t : Finset C) := O P a ∪ t ∪ univ.filter (Risk P a t)

variable {a : Node m} {i : ℕ}
theorem riskSpec (e : Enc a i) (t c) : sat i (riskW P t c) ↔ Risk P a t c := by
  rw [riskW,conj,outsideSpec e.lt,anySpec,Risk]
  apply and_congr
  · apply forall_congr';intro x;apply forall_congr';intro _
    by_cases h : P.color x = c <;> simp [h,invert e.lt,horSpec P e]
  · apply exists_congr;intro d;apply and_congr_right;intro _
    by_cases h : d.c = c ∧ can t d
    · rw [if_pos h]
      simp only [conj,outsideSpec e.lt,occSpec P e,invert e.lt,insideSpec e.lt,
        e.real,horSpec P e,not_not,h.1,h.2,true_and,Finset.subset_iff]
    · rw [if_neg h];simp only [iff_false_left (zero i)]
      exact fun l => h ⟨l.1,l.2.1⟩

theorem initialSpec (e : Enc a i) (t c) :
    sat i (initialW P t c) ↔ c ∈ O P a ∪ t := by
  by_cases h : c ∈ t <;> simp [initialW,h,fullSpec,e.lt,occSpec P e]

theorem paidSpec (e : Enc a i) (t c) :
    sat i (paidW P t c) ↔ c ∈ fill P a t := by
  simp [paidW,fill,riskSpec P e,initialSpec P e,or_assoc]

theorem enough (pass : over P = 0) (v : Valid P a) (t : Finset C) (sub : t ⊆ Free P a)
    (smallT : (O P a).card + t.card ≤ weightOf a) :
    (fill P a t).card ≤ weightOf a := by
  have init : (O P a ∪ t).card ≤ weightOf a := (card_union_le ..).trans smallT
  by_cases poss : ∃ d ∈ P.data, can t d
  · obtain ⟨i,e⟩ := encode P v
    have none : ¬sat i (over P) := by rw [pass]; exact zero _
    have no : ¬sat i (capacityW P t) := fun h => none ((anySpec _ _ _).2 ⟨_,complete t,h⟩)
    rw [capacityW,if_pos poss,conj,conj,invert e.lt,invert e.lt,
      moreSpec e.lt _ _ _ (small i (paidW P t)),moreSpec e.lt _ _ _ (small i (initialW P t)),
      weight i allC _ _ (List.nodup_finRange _) (List.toFinset_finRange _) (paidSpec P e t),
      weight i allC _ _ (List.nodup_finRange _) (List.toFinset_finRange _) (initialSpec P e t),
      costSpec e,Nat.add_zero] at no
    refine Nat.le_of_not_lt fun g => no ⟨⟨?_,Nat.not_lt_of_le init⟩,g⟩
    rw [anySpec]
    rintro ⟨c,_,k⟩
    by_cases h : c ∈ t
    · rw [if_pos h,invert e.lt,freeSpec P e] at k
      exact k (sub h)
    · rw [if_neg h] at k;exact zero _ k
  · refine (card_le_card (show fill P a t ⊆ O P a ∪ t from ?_)).trans init
    intro c hc
    rcases mem_union.mp hc with k|k
    · exact k
    obtain ⟨_,d,h,_,b,_⟩ := (mem_filter.mp k).2
    exact (poss ⟨d,h,b⟩).elim
end
end Relative.Chip
