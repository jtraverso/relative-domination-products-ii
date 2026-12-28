import Relative.Lift
import Relative.Triple
namespace Relative
open Finset SimpleGraph
variable {a : ℕ}
def key (p : Profiles a) := 3 * p.1.val + grp p.2
abbrev Edge (a : ℕ) := {z : Profiles a × Profiles a // key z.1 < key z.2}
abbrev V (a : ℕ) := Rows a ⊕ Edge a
def real (x : Rows a) : V a := .inl x
def out (e : Edge a) : V a := .inr e
def port (x : Rows a) : Profiles a := (x.1, personal x.2)
def joined : V a → V a → Prop
  | .inl x, .inl y => matchesRow (port x) y
  | .inl x, .inr e | .inr e, .inl x => matchesRow e.val.1 x ∨ matchesRow e.val.2 x
  | .inr _, .inr _ => True

theorem loops : ∀ v : V a, joined v v
  | .inl _ => ⟨rfl,refl _⟩
  | .inr _ => trivial

theorem symmetric : ∀ v w : V a, joined v w → joined w v
  | .inl _, .inl _, ⟨e,f⟩ => ⟨e.symm,adjSym _ _ f⟩
  | .inl _, .inr _, h | .inr _, .inl _, h | .inr _, .inr _, h => h

def family (a : ℕ) := graphOf (@joined a) symmetric
theorem traceEq (a : ℕ) : closed (family a) = joined := restore loops symmetric

def horiz : V a → Finset (Profiles a)
  | .inl x => {port x}
  | .inr e => {e.val.1,e.val.2}
def transmission : V a → Finset (Fin a × C)
  | .inl x => {(x.1,tag x.2)}
  | .inr _ => ∅

theorem productLower (J : SimpleGraph H) [Fintype H] (R : Finset H)
    (D : Finset (V a × H))
    (cov : ∀ x : Rows a, ∀ h ∈ R, ∃ o ∈ D, closed (family a □ J) o (real x,h)) :
    7*a * gamma (closed J) R ≤ D.card := by
  have b := profileLift (family a) J R real matchesRow
    (fun i : Fin a × C => (i.1,rep i.2)) (fun x => (x.1,tag x.2))
    overallRank (fun x => ⟨rfl,own _⟩) horiz transmission 2
    (by
      rintro (x|e)
      · simp [horiz,transmission]
      · simp only [horiz,transmission,card_empty, Nat.add_zero]
        exact (card_insert_le _ _).trans (by simp))
    (by
      rw [traceEq]
      rintro (x|e) y f
      · exact ⟨_,mem_singleton_self _,f⟩
      · rcases f with u|u
        · exact ⟨_,mem_insert_self ..,u⟩
        · exact ⟨_,mem_insert_of_mem (mem_singleton_self _),u⟩)
    (fun _ => mem_singleton_self _) D cov
  simp only [Fintype.card_prod,C,Fintype.card_fin] at b
  rw [show a*14 = 2*(7*a) by omega, Nat.mul_assoc] at b
  omega

theorem vizingLower (a : ℕ) (J : SimpleGraph H) [Fintype H] (R : Finset H) :
    7*a * gamma (closed J) R ≤ gamma (closed (family a □ J)) (univ ×ˢ R) := by
  obtain ⟨D,e,h⟩ := gamma_realized (self (family a □ J)) (univ ×ˢ R)
  rw [← e]
  exact productLower J R D (fun x y hy => h _ (mem_product.mpr ⟨mem_univ _,hy⟩))

theorem rankLower (a : ℕ) : 7*a ≤ gamma (closed (family a)) univ := by
  classical
  let J : SimpleGraph Unit := ⊥
  let R : Finset Unit := {()}
  obtain ⟨D,e,h⟩ := gamma_realized (self (family a)) univ
  obtain ⟨S,t,g⟩ := gamma_realized (self J) R
  obtain ⟨u,hu,_⟩ := g () (mem_singleton_self _)
  have one : 1 ≤ gamma (closed J) R := t ▸ card_pos.mpr ⟨u,hu⟩
  rw [← e]
  refine (Nat.le_mul_of_pos_right _ one).trans ((productLower J R
    (D.image fun d => (d,())) ?_).trans card_image_le)
  intro x y _
  obtain ⟨d,hd,f⟩ := h (real x) (mem_univ _)
  exact ⟨_,mem_image_of_mem (fun d => (d,())) hd,
    (cell _ _ _ _ _ _).mpr (.inl ⟨Subsingleton.elim ..,f⟩)⟩

def pair (i : Fin a) (p q : P) (h : grp p < grp q) : Edge a :=
  ⟨((i,p),(i,q)), Nat.add_lt_add_left h _⟩

theorem rankUpper (a : ℕ) : gamma (closed (family a)) univ ≤ 7*a := by
  have ord : ∀ j : Fin 7, grp (rep (Fin.ofNat 14 j.val)) <
      grp (rep (Fin.ofNat 14 (j.val+7))) := by decide +kernel
  let make := fun z : Fin a × Fin 7 => out (pair z.1 _ _ (ord z.2))
  let S := univ.image make
  have dom : Dominates joined S univ := by
    rintro (⟨i,x⟩|e) _
    · have h := own x
      have cover : ∀ c : C, ∃ j : Fin 7, rep c = rep (Fin.ofNat 14 j.val) ∨
          rep c = rep (Fin.ofNat 14 (j.val+7)) := by decide +kernel
      obtain ⟨j,b⟩ := cover (tag x)
      refine ⟨_,mem_image_of_mem make (mem_univ (i,j)),?_⟩
      rcases b with b|b
      · rw [b] at h; exact Or.inl ⟨rfl,h⟩
      · rw [b] at h; exact Or.inr ⟨rfl,h⟩
    · exact ⟨_,mem_image_of_mem make (mem_univ (e.val.1.1,0)),trivial⟩
  rw [traceEq]
  exact (gamma_le dom).trans (card_image_le.trans (by simp [Fintype.card_prod,Nat.mul_comm]))

theorem exactRank (a : ℕ) : gamma (closed (family a)) univ = 7*a :=
  Nat.le_antisymm (rankUpper a) (rankLower a)

theorem vizing (a : ℕ) (J : SimpleGraph H) [Fintype H] (R : Finset H) :
    gamma (closed (family a)) univ * gamma (closed J) R ≤
      gamma (closed (family a □ J)) (univ ×ˢ R) := by
  rw [exactRank]; exact vizingLower a J R

end Relative
