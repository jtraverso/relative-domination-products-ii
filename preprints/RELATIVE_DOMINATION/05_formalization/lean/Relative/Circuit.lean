import Relative.Words
import Relative.Models
namespace Relative.Chip
open Finset Bits
abbrev X := Fin 11
abbrev C := Fin 5
def allX := List.finRange 11
def allC := List.finRange 5
abbrev Node (m : ℕ) := State X (Fin m)
def S (k : ℕ) (b : ℕ) := univ.filter (fun x : Fin k => b.testBit x.val)
structure Sig where
  c : C
  o : ℕ
  f : ℕ
  r : ℕ
  h : ℕ
structure Config (m : ℕ) where
  ext : Fin m → ℕ
  color : X → C
  guard : ℕ
  data : List Sig
def baseR (x : X) := base (Fin.ofNat 17 x.val)
def n (m : ℕ) := 9 + m
def flag (m : ℕ) (x : X) : ℕ := if x.val < 9 then input (n m) x.val else 0
def extra (m : ℕ) (y : Fin m) := input (n m) (9 + y.val)
def cost (m : ℕ) := (allX.map (flag m)) ++ (List.finRange m).map (extra m)
variable {m : ℕ} (P : Config m)
def sys : System X (Fin m) where
  f i x := (baseR i).testBit x.val = true
  g j x := (P.ext j).testBit x.val = true
  refl := by decide +kernel

def occ (c : C) := anyW allX (fun x => if P.color x = c then flag m x else 0)
def hor (x : X) :=
  (anyW allX (fun i => if (baseR i).testBit x.val then flag m i else 0)) |||
  (anyW (List.finRange m) (fun j => if (P.ext j).testBit x.val then extra m j else 0))
def miss (c : C) := anyW allX (fun x => if P.color x = c then neg (n m) (hor P x) else 0)
def freeW (c : C) := neg (n m) (occ P c ||| miss P c)
def total := allC.map (fun c => occ P c ||| freeW P c)
def bad := more (n m) (total P) (cost m) 0

noncomputable section
open scoped Classical
def O (a : Node m) := a.1.image P.color
def H (a : Node m) (x : X) := (sys P).horizontal a x
def Need (a : Node m) := univ.filter (fun c => ∃ x, P.color x = c ∧ ¬ H P a x)
def Free (a : Node m) := univ \ (O P a ∪ Need P a)
def Valid (a : Node m) := weightOf a < 5 ∧ (sys P).test a ∅
def Defect (a : Node m) := weightOf a < (O P a).card + (Free P a).card

structure Enc (a : Node m) (i : ℕ) : Prop where
  lt : i < 2^(n m)
  real : ∀ x, sat i (flag m x) ↔ x ∈ a.1
  ext : ∀ y, sat i (extra m y) ↔ y ∈ a.2

theorem encode {a : Node m} (h : Valid P a) : ∃ i, Enc a i := by
  have iso : ∀ x : X, 9 ≤ x.val → ∀ y : X, (baseR x).testBit y.val = true → y = x :=
    by decide +kernel
  have lo (x : X) (hx : x ∈ a.1) : x.val < 9 := by
    obtain ⟨y,t,d,_⟩ := h.2.1 x hx
    exact Nat.lt_of_not_ge fun g => d (iso x g y t)
  let f (j : ℕ) : Prop :=
    if u : j < 9 then (⟨j,by omega⟩ : X) ∈ a.1
    else if t : j-9 < m then (⟨j-9,t⟩ : Fin m) ∈ a.2 else False
  obtain ⟨i,b,e⟩ := realize (n m) f
  refine ⟨i,b,?_,?_⟩
  · intro x
    unfold flag
    by_cases d : x.val < 9
    · rw [if_pos d,e _ (by unfold n;omega)]
      simp [f,d]
    · simp [d,show x ∉ a.1 from fun g => d (lo _ g)]
  · intro y
    unfold extra
    rw [e _ (by unfold n;omega)]
    simp [f,show ¬ 9+y.val < 9 by omega]

variable {a : Node m} {i : ℕ}
theorem costSpec (e : Enc a i) : wt i (cost m) = weightOf a := by
  unfold cost
  have add (l t : List ℕ) : wt i (l++t) = wt i l + wt i t := by simp [wt]
  rw [add,weight i allX _ a.1 (List.nodup_finRange _) (List.toFinset_finRange _) e.real,
    weight i _ _ a.2 (List.nodup_finRange _) (List.toFinset_finRange _) e.ext]
  rfl

theorem occSpec (e : Enc a i) (c) : sat i (occ P c) ↔ c ∈ O P a := by
  rw [occ,anySpec,O,mem_image]
  simp only [allX,List.mem_finRange,true_and]
  apply exists_congr; intro x
  by_cases b : P.color x = c <;> simp [b,e.real]

theorem horSpec (e : Enc a i) (x) : sat i (hor P x) ↔ H P a x := by
  rw [hor,disj,anySpec,anySpec]
  simp only [allX,List.mem_finRange,true_and,H,System.horizontal,sys]
  apply or_congr
  · apply exists_congr;intro j
    cases (baseR j).testBit x.val <;> simp [e.real]
  · apply exists_congr;intro j
    cases (P.ext j).testBit x.val <;> simp [e.ext]

theorem missSpec (e : Enc a i) (c) : sat i (miss P c) ↔ c ∈ Need P a := by
  rw [miss,anySpec,Need,mem_filter]
  simp only [allX,List.mem_finRange,mem_univ,true_and]
  apply exists_congr; intro x
  by_cases b : P.color x = c <;> simp [b,invert e.lt,horSpec P e]

theorem freeSpec (e : Enc a i) (c) : sat i (freeW P c) ↔ c ∈ Free P a := by
  simp [freeW,invert e.lt,occSpec P e,missSpec P e,Free]

theorem fullCount (e : Enc a i) :
    wt i (total P) = (O P a).card + (Free P a).card := by
  have d : Disjoint (O P a) (Free P a) := disjoint_left.mpr fun _ u t =>
    (mem_sdiff.mp t).2 (mem_union_left _ u)
  rw [← card_union_of_disjoint d]
  apply weight i allC _ _ (List.nodup_finRange _) (List.toFinset_finRange _)
  intro c; simp [freeSpec P e,occSpec P e]

theorem small (i) (f : C → ℕ) : wt i (allC.map f) ≤ 5 := by
  unfold wt
  exact List.countP_le_length.trans (by simp [allC])

theorem badSpec (e : Enc a i) : sat i (bad P) ↔ Defect P a := by
  have l : wt i (total P) ≤ 5 := small i _
  rw [bad,moreSpec e.lt _ _ _ l,costSpec e,fullCount P e]
  rfl
end
end Relative.Chip
