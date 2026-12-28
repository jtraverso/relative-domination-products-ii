import Relative.Rank
namespace Relative
open Finset

abbrev T := Fin 31
abbrev P := Fin 49
abbrev C := Fin 14
def grp (p : P) : ℕ := p.val / 17
def pos (x : T) : ℕ := x.val / 11
def toB (p : P) : Fin 17 := Fin.ofNat 17 p.val
def toK (p : P) : Fin 15 := Fin.ofNat 15 (p.val - 34)
def mask (p : P) : ℕ :=
  if grp p = 2 then core (toK p) else base (toB p)
def touches (p : P) (x : T) : Prop :=
  grp p = pos x ∧ (mask p).testBit (x.val % 11) = true
instance (p : P) (x : T) : Decidable (touches p x) := by unfold touches; infer_instance
def personal (x : T) : P := Fin.ofNat 49 (pos x * 17 + x.val % 11)
def rep (c : C) : P := Fin.ofNat 49
  ([0,1,7,13,14,17,18,24,30,31,34,37,39,48][c.val]!)
def tag (x : T) : C := Fin.ofNat 14
  ([0,0,0,0,3,1,4,2,2,4,3,5,5,5,5,8,6,9,7,7,9,8,10,12,12,11,11,10,10,13,13][x.val]!)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
theorem own : ∀ x, touches (rep (tag x)) x := by decide +kernel
theorem refl : ∀ x, touches (personal x) x := by decide +kernel
theorem adjSym : ∀ x y, touches (personal x) y → touches (personal y) x := by decide +kernel
theorem bound (p : P) : grp p < 3 := by unfold grp; omega

theorem tripleRank (s : Finset P) (cover : ∀ x, ∃ p ∈ s, touches p x) : 14 ≤ s.card := by
  let A (i : ℕ) := s.filter (fun p => grp p = i)
  have five (i : ℕ) (hi : i < 2) : 5 ≤ (A i).card := by
    refine (safeSound _ _ _ _ ((A i).image toB) baseOK ?_).trans card_image_le
    intro x hx
    have h : x < 11 := by simp at hx; omega
    let y : T := ⟨11*i+x,by omega⟩
    obtain ⟨p,hp,eq,b⟩ := cover y
    have e : grp p = i := by rw [eq]; unfold pos; dsimp [y]; omega
    have u : y.val % 11 = x := by dsimp [y]; omega
    simp only [mask,e,if_neg (show i ≠ 2 by omega),u] at b
    exact Or.inr ⟨_,mem_image_of_mem toB (show p ∈ A i from mem_filter.mpr ⟨hp,e⟩),b⟩
  have four : 4 ≤ (A 2).card := by
    refine (safeSound _ _ _ _ ((A 2).image toK) coreOK ?_).trans card_image_le
    intro x hx
    have h : x < 9 := by simp at hx; omega
    let y : T := ⟨22+x,by omega⟩
    obtain ⟨p,hp,eq,b⟩ := cover y
    have e : grp p = 2 := by rw [eq]; unfold pos; dsimp [y]; omega
    have u : y.val % 11 = x := by dsimp [y]; omega
    simp only [mask,e,u] at b
    exact Or.inr ⟨_,mem_image_of_mem toK (show p ∈ A 2 from mem_filter.mpr ⟨hp,e⟩),b⟩
  have eq : s.card = ∑ i ∈ ({0,1,2} : Finset ℕ), (A i).card :=
    card_eq_sum_card_fiberwise (f := grp) (by
      intro p _
      have h := bound p
      change grp p ∈ ({0,1,2} : Finset ℕ)
      simp; omega)
  simp at eq
  have h0 := five 0 (by decide)
  have h1 := five 1 (by decide)
  omega

abbrev Rows (a : ℕ) := Fin a × T
abbrev Profiles (a : ℕ) := Fin a × P
variable {a : ℕ}
def matchesRow (p : Profiles a) (x : Rows a) : Prop := p.1 = x.1 ∧ touches p.2 x.2
theorem overallRank (s : Finset (Profiles a))
    (cov : ∀ x, ∃ y ∈ s, matchesRow y x) : Fintype.card (Fin a × C) ≤ s.card := by
  let S (i : Fin a) := s.filter (fun p => p.1 = i)
  have h (i : Fin a) : 14 ≤ (S i).card := by
    refine (tripleRank ((S i).image Prod.snd) ?_).trans card_image_le
    intro z
    obtain ⟨p,hp,e,f⟩ := cov (i,z)
    exact ⟨_,mem_image_of_mem _ (show p ∈ S i from mem_filter.mpr ⟨hp,e⟩),f⟩
  have e : s.card = ∑ i, (S i).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) fun p _ => mem_univ p.1
  rw [e]
  simpa [Fintype.card_prod,C] using (monoSum (s := univ) fun i _ => h i)

end Relative
