import Relative.RingNear
namespace Relative.Packets.Wheel
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} (p : Wheel F x)
variable (D : Stock X (Finset X))

variable {D} {v u : D.H}

theorem isLow : ∀ i, lowIndex i → tag i = 0 ∨ tag i = 1 := by
  unfold lowIndex
  decide

theorem sevenMissing (cost : w D v = 2)
    (all : ∀ y, p.c y = 0 ∨ p.c y = 1 → horizontal F D v y)
    (l : p.r 7 ∈ D.A v) : False := by
  let L := localRows F D v
  obtain ⟨lib,lim⟩ := Packets.entries p.h.sat.1 D v
  have t : F.1 (p.r 7) ∈ L := mem_union_left _ (mem_image_of_mem F.1 l)
  have n : (L.erase (F.1 (p.r 7))).card ≤ 1 := by
    rw [card_erase_of_mem t]
    exact Nat.sub_le_iff_le_add.mpr (lim.trans cost.le)
  have existsS : ∃ s ∈ F.2, ∀ u ∈ L.erase (F.1 (p.r 7)), u = s := by
    by_cases e : (L.erase (F.1 (p.r 7))).Nonempty
    · obtain ⟨s,a⟩ := e
      exact ⟨s,lib (mem_erase.mp a).2,fun u b => card_le_one.mp n u b s a⟩
    exact ⟨_,p.h.sat.1.2.2.1 x,fun u b => (e ⟨u,b⟩).elim⟩
  obtain ⟨s,a,j⟩ := existsS
  apply p.gap 6 (.inr rfl) s a
  intro i f ne
  obtain ⟨u,b,k⟩ := all _ (by rw [p.atRow];exact isLow i f)
  have neq : u ≠ F.1 (p.r 7) := by
    rintro rfl
    have g : ∀ l, lowIndex l → l ≠ 6 → cycleMatrix p.chord 7 l = false := by
      unfold lowIndex
      cases p.chord <;> decide
    rw [p.mat,g _ f ne] at k
    contradiction
  exact j u (mem_erase.mpr ⟨neq,b⟩) ▸ k

variable (m : D.Minimal (sys F p.h.sat.1) 4)
include m in
theorem rescue (a : ext D u) {k} (b : k ∈ p.need D u) {y} (f : p.c y = k)
    (n : ¬ horizontal F D u y) :
    (∃ t, D.J.Adj u t ∧ p.leaf D t ∧ y ∈ D.A t) ∨ (p.near D u ∧ y = p.r 3) := by
  obtain ⟨t,e,g,l⟩ := p.source m b f n
  rw [← f] at l
  by_cases z : ext D t
  · have q := Stock.two m (D.J.symm e)
    have j := card_pos.mpr a
    exact .inl ⟨_,e,p.blocked z (by unfold w;omega) g l,g⟩
  by_cases s : p.special D t
  · refine .inr ⟨⟨t,e,s⟩,?_⟩
    rcases p.atPair s g with rfl|rfl
    · rw [p.holds s,atRow] at l
      exact (l (by decide)).elim
    rfl
  rw [hold,if_neg z,if_neg s] at l
  exact (l (mem_image_of_mem _ g)).elim

include m in
theorem leafWhole (b : p.leaf D v) (e : D.J.Adj v u) (a : ext D u)
    (l : w D u = 1) (n : ¬ p.near D v) : p.need D v ⊆ whole F p.c D v := by
  intro k d
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y f
  by_contra t
  obtain ⟨z,r,g,_⟩ := (p.rescue m b.1 d f t).resolve_right (fun i => n i.1)
  have h := p.unique m b e a z r g.1
  subst z
  exact absurd (g.2.1.symm.trans l) (by decide)

include m in
theorem unitShort (b : p.leaf D v) (a : ext D u) (l : w D u = 1)
    (only : ∀ t, D.J.Adj u t → p.leaf D t → t = v)
    (both : ∀ k, k = 0 ∨ k = 1 → k ∈ p.need D u) : False := by
  have c := card_pos.mpr a
  have d := card_pos.mpr b.1
  have r := b.2.1
  unfold w at l r
  obtain ⟨s,z⟩ := card_eq_one.mp (show (D.B u).card = 1 by omega)
  have zero := card_eq_zero.mp (show (D.A u).card = 0 by omega)
  obtain ⟨t,lib,_⟩ := (Stock.replace m u (D.B u) Subset.rfl a ∅ (by simp)).2
  obtain ⟨j,f,o⟩ := lib
  rw [z,mem_singleton] at f
  subst j
  have one : ∃ y, (y = 2 ∨ y = 6) ∧
      ∀ i ∈ D.A v, p.c i = 0 ∨ p.c i = 1 → i = p.r y := by
    by_cases k : ∃ y ∈ D.A v, p.c y = 0 ∨ p.c y = 1
    · obtain ⟨y,k,ab⟩ := k
      have no : ¬ Full p.c (p.c y) (F.1 y) := by
        intro full
        have q := p.fullKept k full
        rw [b.2.2] at q
        contradiction
      obtain ⟨i,good,rfl⟩ := p.lostPair ab no
      exact ⟨i,good,fun j g _ => card_le_one.mp (by omega) j g _ k⟩
    exact ⟨2,.inl rfl,fun i g t => (k ⟨i,g,t⟩).elim⟩
  obtain ⟨y,q,h⟩ := one
  apply p.gap y q s o.1
  intro j low ne
  have f : p.c (p.r j) = 0 ∨ p.c (p.r j) = 1 := by rw [atRow];exact isLow j low
  by_cases w : horizontal F D u (p.r j)
  · exact (exteriorOnly w (by simp [zero]) z).2
  rcases p.rescue m a (both _ f) rfl w with ⟨i,e,g,t⟩|⟨_,eq⟩
  · exact (ne (p.inj (h _ (only i e g ▸ t) f))).elim
  rw [eq,atRow] at f
  exact absurd f (by decide)

end
end Relative.Packets.Wheel
