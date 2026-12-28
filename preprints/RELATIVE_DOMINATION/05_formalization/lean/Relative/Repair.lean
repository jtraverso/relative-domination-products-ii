import Relative.Basic
namespace Relative
open Finset

variable {H C : Type*} [DecidableEq C]

/-- A maximal partial solution avoids having to choose a spanning tree. -/
theorem omissions [Nonempty C] (E : H → H → Prop)
    (symm : ∀ u v, E u v → E v u) (irr : ∀ u, ¬ E u u)
    (D : Finset H) (T : H → Finset C)
    (link : ∀ v ∈ D, ∃ u ∈ D, E v u)
    (pair : ∀ v ∈ D, ∀ u ∈ D, E v u → 1 < (T v ∩ T u).card) :
    ∃ f : H → C, ∀ v ∈ D, f v ∈ T v ∧ ∃ u ∈ D, E v u ∧ f v ∈ T u ∧ f v ≠ f u := by
  classical
  let P (S : Finset H) := ∃ f : H → C, ∀ v ∈ S, f v ∈ T v ∧
    ∃ u ∈ S, E v u ∧ f v ∈ T u ∧ f v ≠ f u
  have ne : (D.powerset.filter P).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ => Classical.arbitrary C,by simp⟩⟩
  obtain ⟨S,hS,best⟩ := exists_max_image _ Finset.card ne
  obtain ⟨sub,f,ok⟩ := mem_filter.mp hS
  have sd := mem_powerset.mp sub
  by_cases e : D ⊆ S
  · rw [Subset.antisymm e sd]
    exact ⟨f,ok⟩
  obtain ⟨v,hv,nv⟩ := exists_of_ssubset (show S ⊂ D from ⟨sd,e⟩)
  obtain ⟨u,hu,vu⟩ := link v hv
  have neq : u ≠ v := by intro h; subst u; exact irr v vu
  have large := pair v hv u hu vu
  obtain ⟨x,hx,nx⟩ := exists_mem_ne large (f u)
  obtain ⟨y,hy,ny⟩ := exists_mem_ne large x
  let g (w : H) := if w ∈ S then f w else if w = v then x else y
  have same (w) (hw : w ∈ S) : g w = f w := if_pos hw
  have gv : g v = x := by simp [g,nv]
  have diff : x ≠ g u := by
    by_cases h : u ∈ S
    · rw [same u h]; exact nx
    · simp [g,h,neq,Ne.symm ny]
  let W := insert v (insert u S)
  have big : W ∈ D.powerset.filter P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv (insert_subset hu sd)),g,?_⟩
    intro w hw
    by_cases t : w ∈ S
    · obtain ⟨a,j,b,c,d,z⟩ := ok w t
      rw [same w t]
      exact ⟨a,j,mem_insert_of_mem (mem_insert_of_mem b),c,d,by rw [same j b];exact z⟩
    rcases mem_insert.mp hw with rfl|rest
    · rw [gv]
      exact ⟨(mem_inter.mp hx).1,u,mem_insert_of_mem (mem_insert_self ..),vu,
        (mem_inter.mp hx).2,diff⟩
    rcases mem_insert.mp rest with rfl|r
    · have gu : g w = y := by simp [g,t,neq]
      rw [gu]
      exact ⟨(mem_inter.mp hy).2,v,mem_insert_self ..,symm _ _ vu,
        (mem_inter.mp hy).1,by rw [gv];exact ny⟩
    · exact (t r).elim
  have lt : S.card < W.card := card_lt_card
    ((ssubset_iff_of_subset (show S ⊆ W from fun _ h =>
      mem_insert_of_mem (mem_insert_of_mem h))).mpr ⟨v,mem_insert_self ..,nv⟩)
  exact (Nat.not_le_of_lt lt (best W big)).elim

end Relative
