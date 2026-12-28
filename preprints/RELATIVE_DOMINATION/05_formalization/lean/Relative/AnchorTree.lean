import Mathlib.Data.Fintype.Option
import Relative.Static
import Relative.Rank

namespace Relative.AnchorTree
open Finset Static
abbrev X := Fin 11
abbrev P := Fin 17
abbrev C := Fin 5
def real (x : X) : P := ⟨x.val,by omega⟩
def hit (p : P) (x : X) := (base p).testBit x.val = true
instance (p : P) (x : X) : Decidable (hit p x) := by unfold hit;infer_instance

abbrev Labels := X → Option X
abbrev Paint := X → Option C

/-- A partial assignment names a color by a representative row.
Unexamined rows still name themselves. -/
def Agrees (f : Paint) (d : Labels) := ∀ x, (d x).bind f = f x
def Distinct (f : Paint) (r : Finset X) :=
  none ∉ r.image f ∧ (r.image f).card = r.card

inductive Tree where
  | leaf (rows : List P) (spare : List X)
  | split (x : X) (unused newColor : Tree) (old : X → Tree)

def Stop (d : Labels) (a : List P) (s : List X) : Prop :=
  a.length ≤ 3 ∧ a.length + s.length < 5 ∧
  ∀ x : X, (∀ p ∈ a, ¬ hit p x) →
    d x = none ∨ (∃ y ∈ s, d x = some y) ∨
      ∃ y : X, real y ∈ a ∧ d x = d y
instance (d : Labels) (a : List P) (s : List X) : Decidable (Stop d a s) := by
  unfold Stop;infer_instance

def check : ℕ → Tree → Finset X → Labels → Bool
  | 0,_,_,_ => false
  | _+1,.leaf a s,_,d => decide (Stop d a s)
  | k+1,.split x u v o,r,d =>
    check k u r (Function.update d x none) &&
    (if r.card < 5 then check k v (insert x r) (Function.update d x (some x)) else true) &&
    ((List.finRange 11).all (fun y => if y ∈ r then check k (o y) r (Function.update d x (some y)) else true))

theorem assign (K : C → X → Prop) (h : Anchors real hit (fun a => a.card ≤ 3) K) :
    ∃ f : Paint, ∀ x c, f x = some c ↔ K c x := by
  classical
  have p (x : X) : ∃ v : Option C, ∀ c, v = some c ↔ K c x := by
    by_cases ex : ∃ c, K c x
    · obtain ⟨c,t⟩ := ex
      refine ⟨some c,fun b => ⟨?_,fun z => congrArg some (h.2.1 _ _ x t z)⟩⟩
      intro e
      exact Option.some.inj e ▸ t
    · exact ⟨none,fun c => iff_of_false (by simp) (fun t => ex ⟨c,t⟩)⟩
  choose f hf using p
  exact ⟨f,hf⟩

variable {K : C → X → Prop} {f : Paint} {d : Labels} {r : Finset X}

theorem stopSound (h : Anchors real hit (fun a => a.card ≤ 3) K)
    (paint : ∀ x c, f x = some c ↔ K c x) (e : Agrees f d)
    (a : List P) (s : List X) (bad : Stop d a s) : False := by
  classical
  let A := a.toFinset
  let F := forced real hit K A
  have upper : F.card ≤ a.length := (h.2.2 A
    ((List.toFinset_card_le (l := a)).trans bad.1)).trans (List.toFinset_card_le a)
  have outside : (univ \ F).image some ⊆ s.toFinset.image f := by
    intro z hz
    obtain ⟨c,m,rfl⟩ := mem_image.mp hz
    have nc : ¬ Force real hit K A c := fun w =>
      (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,w⟩)
    have missing : ¬ ∀ x, K c x → ∃ p ∈ A, hit p x := fun w => nc (.inr w)
    push Not at missing
    obtain ⟨x,k,n⟩ := missing
    have val : (d x).bind f = some c := (e x).trans ((paint x c).mpr k)
    rcases bad.2.2 x (fun p t => n p (List.mem_toFinset.mpr t)) with b|⟨y,t,b⟩|⟨y,t,b⟩
    · rw [b] at val;contradiction
    · rw [b] at val
      exact mem_image.mpr ⟨y,List.mem_toFinset.mpr t,val⟩
    · rw [b,e] at val
      exact (nc (.inl ⟨y,(paint y c).mp val,List.mem_toFinset.mpr t⟩)).elim
  have l := ((card_le_card outside).trans card_image_le).trans (List.toFinset_card_le s)
  rw [card_image_of_injective _ (fun _ _ t => Option.some.inj t)] at l
  have eq := card_sdiff_add_card_eq_card (subset_univ F)
  have five : (univ : Finset C).card = 5 := by decide
  have b := bad.2.1
  omega

theorem update (e : Agrees f d) (x : X) (y : Option X) (eq : y.bind f = f x) :
    Agrees f (Function.update d x y) := by
  intro z
  by_cases b : z = x
  · subst z;simp [eq]
  · rw [Function.update_of_ne b,e]

theorem fresh (ok : Distinct f r) (x : X) (m : f x ∉ r.image f) (n : f x ≠ none) :
    r.card < 5 ∧ Distinct f (insert x r) := by
  have ne : x ∉ r := fun t => m (mem_image_of_mem _ t)
  have k : Distinct f (insert x r) := by
    unfold Distinct
    rw [image_insert,card_insert_of_notMem m,card_insert_of_notMem ne,ok.2]
    exact ⟨fun z => (mem_insert.mp z).elim (fun t => n t.symm) ok.1,rfl⟩
  have u := card_le_univ (insert none ((insert x r).image f))
  rw [card_insert_of_notMem k.1,k.2,card_insert_of_notMem ne] at u
  have w : Fintype.card (Option C) = 6 := by decide
  exact ⟨by omega,k⟩

theorem sound (h : Anchors real hit (fun a => a.card ≤ 3) K)
    (paint : ∀ x c, f x = some c ↔ K c x) (k : ℕ) (t : Tree)
    (ok : Distinct f r) (e : Agrees f d) (cert : check k t r d = true) : False := by
  induction k generalizing t r d with
  | zero => simp [check] at cert
  | succ k ih =>
    cases t with
    | leaf a s =>
      rw [check,decide_eq_true_eq] at cert
      exact stopSound h paint e a s cert
    | split x u v o =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true] at cert
      by_cases n : f x = none
      · exact ih _ ok (update e x none n.symm) cert.1.1
      by_cases m : f x ∈ r.image f
      · obtain ⟨y,z,b⟩ := mem_image.mp m
        have pass := cert.2 y (List.mem_finRange y)
        rw [if_pos z] at pass
        exact ih _ ok (update e x (some y) b) pass
      obtain ⟨small,more⟩ := fresh ok x m n
      have pass := cert.1.2
      rw [if_pos small] at pass
      exact ih _ more (update e x (some x) rfl) pass
end Relative.AnchorTree
