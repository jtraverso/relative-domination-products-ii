import Relative.Universal
namespace Relative.FullLoss
open Finset
open scoped Classical
noncomputable section
variable {X C H : Type} [DecidableEq C] [Fintype C] [Nonempty C]

def select (O : Finset C) : C :=
  if h : O.Nonempty then h.choose else Classical.arbitrary C

def fill (O t : Finset C) (w : ℕ) : Finset C :=
  if O ∪ t = ∅ ∧ 0 < w then {Classical.arbitrary C} else O ∪ t

variable (A : Table H X C)

/-- A loss in a full palette can only harm a receiver of weight zero.
For each color it suffices to protect one row at such receivers. -/
theorem pass (many : 3 ≤ Fintype.card C)
    (pick : ∀ a n, A.pick a n = select (A.O a))
    (make : ∀ a t, A.fill a t = fill (A.O a) t (A.w a))
    (bad : ∀ a, A.valid a → A.exceptional a →
      Fintype.card C ≤ A.w a + 1 ∧
      ∃ c, A.O a = {c} ∧ c ∈ A.need a ∧ A.free a = univ.erase c)
    (guard : ∀ c, ∃ x, A.col x = c ∧ (∀ a, A.w a = 0 → ¬ A.hor a x) ∧
      ∀ a, A.valid a → A.exceptional a → ¬ A.row a x) : A.Pass := by
  constructor
  · intro a u d
    obtain ⟨z,c,t,_,e⟩ := bad a u d
    rw [t,e,card_singleton,add_comm,card_erase_add_one (mem_univ _),card_univ]
    exact z
  · intro a u d n v
    obtain ⟨_,c,t,m,_⟩ := bad a u d
    have s : (A.O a).Nonempty := ⟨c,by simp [t]⟩
    have q := s.choose_spec
    have f : s.choose = c := mem_singleton.mp (t ▸ q)
    rw [pick,select,dif_pos s,f]
    exact ⟨by simp [t],v.1 m⟩
  · intro a b u v d f _ n _
    obtain ⟨_,c,t,_,e⟩ := bad a u d
    obtain ⟨_,k,_,_,l⟩ := bad b v f
    have h := n c (by simp [t])
    rw [l] at h
    have z : c = k := by simpa using h
    rw [e,l,z,inter_self]
    have r := card_erase_add_one (mem_univ k)
    rw [card_univ] at r
    omega
  intro b _ t _ p
  have fit : A.O b ⊆ A.fill b t ∧ t ⊆ A.fill b t ∧ (A.fill b t).card ≤ A.w b := by
    rw [make,fill]
    split
    next h =>
      have j := union_eq_empty.mp h.1
      rw [j.1,j.2,card_singleton]
      exact ⟨empty_subset _,empty_subset _,h.2⟩
    exact ⟨subset_union_left,subset_union_right,(card_union_le ..).trans p⟩
  refine ⟨fit.1,fit.2.1,fit.2.2,?_⟩
  intro c m
  by_cases h : ∃ a, A.pool b t c a
  · obtain ⟨a,u,d,_,r,_,n,_,_,e⟩ := h
    obtain ⟨_,j,v,_,f⟩ := bad a u d
    have s : (A.O a).Nonempty := ⟨j,by simp [v]⟩
    have q := s.choose_spec
    rw [pick,select,dif_pos s] at e
    have y : c = j := e.symm.trans (mem_singleton.mp (v ▸ q))
    have z : A.w b = 0 := by
      by_contra! w
      have p' : (A.fill b t).Nonempty := by
        rw [make,fill]
        split
        · exact singleton_nonempty _
        next h' => exact nonempty_iff_ne_empty.mpr (fun k => h' ⟨k,Nat.pos_of_ne_zero w⟩)
      obtain ⟨i,g⟩ := p'
      have ij : i ≠ j := fun k => m ((k.trans y.symm) ▸ g)
      exact r _ (by rw [f];exact mem_erase.mpr ⟨ij,mem_univ _⟩) g
    obtain ⟨x,cx,empty,safe⟩ := guard c
    exact .inr ⟨x,cx,empty b z,fun i h' => safe i h'.1 h'.2.1⟩
  exact .inl h
end
end Relative.FullLoss
