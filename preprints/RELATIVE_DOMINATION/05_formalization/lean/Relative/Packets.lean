import Relative.Absorb
namespace Relative.Packets
open Finset
open scoped Classical
noncomputable section
abbrev C := Fin 4
variable {H : Type} [Fintype H]

def wants (J : SimpleGraph H) (R : Finset H) (keep : H → Finset C) (v : H) :=
  univ.filter fun k => v ∈ R ∧ ∀ u, J.Adj v u → k ∉ keep u

structure Rule (H : Type) [Fintype H] where
  J : SimpleGraph H
  R : Finset H
  bad : H → Prop
  ext : H → Prop
  keep : H → Finset C
  base : H → Finset C
  cost : H → ℕ
  paid : ∀ v, keep v ⊆ base v ∧ (base v).card ≤ cost v
  pos : ∀ v, ext v → 1 ≤ cost v
  mixed : ∀ v, bad v → ext v
  unique : ∀ v, bad v → ∀ u, J.Adj v u → ext u →
    (2 ≤ cost v ∧ keep v = ∅) ∧ ∀ t, J.Adj v t → ext t → u = t
  home : ∀ v, (∀ u, J.Adj v u → ¬ (bad v ∧ ext u) ∧ ¬ (bad u ∧ ext v)) →
    wants J R keep v ⊆ base v
  small : ∀ v, bad v → ∀ u, J.Adj v u → ext u → cost u = 1 →
    (∀ t, J.Adj u t → bad t → t = v) → keep u = ∅ ∧
    (wants J R keep v ∪ wants J R keep u).card ≤ 3

namespace Rule
variable (p : Rule H)
def link (v u : H) := p.bad v ∧ p.J.Adj v u ∧ p.ext u
def points (v u : H) := p.link v u ∧
  (¬ p.bad u ∨ (Fintype.equivFin H u).val < (Fintype.equivFin H v).val)
def root (v : H) := if a : ∃ u, p.points v u then a.choose else v
def fiber (v : H) := univ.filter fun u => p.root u = v

theorem parent {u v} (a : p.points v u) : p.root v = u := by
  have t := show ∃ w, p.points v w from ⟨u,a⟩
  have h := t.choose_spec
  rw [root,dif_pos t]
  exact (p.unique _ a.1.1 _ h.1.2.1 h.1.2.2).2 _ a.1.2.1 a.1.2.2

theorem fixed {u v} (a : p.points v u) : p.root u = u := by
  rw [root,dif_neg]
  rintro ⟨t,b⟩
  have e := (p.unique _ b.1.1 _ b.1.2.1 b.1.2.2).2 _ (p.J.symm a.1.2.1) (p.mixed _ a.1.1)
  subst t
  exact (not_lt_of_ge (a.2.resolve_left (not_not.mpr b.1.1)).le)
    (b.2.resolve_left (not_not.mpr a.1.1))

theorem linked {u v} (b : p.bad v) (j : p.J.Adj v u) (e : p.ext u) :
    p.root v = p.root u := by
  by_cases a : p.points v u
  · rw [p.parent a,p.fixed a]
  have f : p.bad u := by_contra fun d => a ⟨⟨b,j,e⟩,.inl d⟩
  have d : (Fintype.equivFin H v).val < (Fintype.equivFin H u).val := by
    have ne : (Fintype.equivFin H v).val ≠ (Fintype.equivFin H u).val :=
      fun t => j.ne ((Fintype.equivFin H).injective (Fin.ext t))
    exact lt_of_le_of_ne (le_of_not_gt fun t => a ⟨⟨b,j,e⟩,.inr t⟩) ne
  have r : p.points u v := ⟨⟨f,p.J.symm j,p.mixed _ b⟩,.inr d⟩
  rw [p.fixed r,p.parent r]

theorem inside {v u} (m : u ∈ p.fiber v) : p.root u = v := (mem_filter.mp m).2
theorem member (u) : u ∈ p.fiber (p.root u) := mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem child {v u} (m : u ∈ p.fiber v) (n : u ≠ v) : p.points u v := by
  have t := p.inside m
  rw [root] at t
  split at t
  next a => exact t ▸ a.choose_spec
  contradiction

theorem plan (v) :
    ∃ L : H → Finset C,
      (∑ u ∈ p.fiber v, (L u).card) ≤ ∑ u ∈ p.fiber v, p.cost u ∧
      ∀ u ∈ p.fiber v, p.keep u ⊆ L u ∧
        ∀ k ∈ wants p.J p.R p.keep u, ∃ z ∈ p.fiber v, k ∈ L z ∧ closed p.J z u := by
  by_cases t : ∃ u ∈ p.fiber v, u ≠ v
  swap
  · refine ⟨p.base,monoSum fun u _ => (p.paid u).2,?_⟩
    intro u m
    have e : u = v := by_contra fun n => t ⟨u,m,n⟩
    subst u
    have f := p.inside m
    have no w (j : p.J.Adj v w) (z : p.root v = p.root w) :=
      t ⟨w,mem_filter.mpr ⟨mem_univ _,z.symm.trans f⟩,j.ne.symm⟩
    have r := p.home v (fun w j =>
      ⟨fun a => no _ j (p.linked a.1 j a.2),fun a => no _ j (p.linked a.1 (p.J.symm j) a.2).symm⟩)
    exact ⟨(p.paid _).1,fun _ h => ⟨_,m,r h,self _ _⟩⟩
  obtain ⟨u,m,n⟩ := t
  have a := p.child m n
  have mv : v ∈ p.fiber v := mem_filter.mpr ⟨mem_univ _,p.fixed a⟩
  have donor w (l : w ∈ p.fiber v) (f : w ≠ v) : 2 ≤ p.cost w ∧ p.keep w = ∅ := by
    have g := (p.child l f).1
    exact (p.unique _ g.1 _ g.2.1 g.2.2).1
  have complete (s : Finset C) (b : s.card ≤ ∑ u ∈ p.fiber v, p.cost u)
      (safe : p.keep v ⊆ s) (all : ∀ w ∈ p.fiber v, wants p.J p.R p.keep w ⊆ s) :
      ∃ L : H → Finset C, (∑ u ∈ p.fiber v, (L u).card) ≤ ∑ u ∈ p.fiber v, p.cost u ∧
        ∀ u ∈ p.fiber v, p.keep u ⊆ L u ∧
          ∀ k ∈ wants p.J p.R p.keep u, ∃ z ∈ p.fiber v, k ∈ L z ∧ closed p.J z u := by
    refine ⟨fun w => if w = v then s else ∅,?_,?_⟩
    · rw [← sum_erase_add _ _ mv]
      have z : (∑ w ∈ (p.fiber v).erase v, (if w = v then s else ∅).card) = 0 :=
        sum_eq_zero fun w t' => by simp [(mem_erase.mp t').1]
      simpa only [z,if_true,zero_add] using b
    intro w l
    constructor
    · by_cases f : w = v
      · simpa [f] using safe
      rw [(donor w l f).2];exact empty_subset _
    intro k h
    refine ⟨v,mv,by simpa using all _ l h,?_⟩
    by_cases f : w = v
    · exact .inl f.symm
    exact .inr (p.J.symm (p.child l f).1.2.1)
  by_cases b : 4 ≤ ∑ u ∈ p.fiber v, p.cost u
  · exact complete univ (by rw [card_univ];exact b) (subset_univ _) (fun _ _ => subset_univ _)
  have lv := p.pos _ a.1.2.2
  have lu := (donor _ m n).1
  have sum := sum_erase_add (p.fiber v) p.cost mv
  have um : u ∈ (p.fiber v).erase v := mem_erase.mpr ⟨n,m⟩
  have su := sum_erase_add ((p.fiber v).erase v) p.cost um
  have only w (d : w ∈ p.fiber v) : w = u ∨ w = v := by
    by_contra! f
    have g := (donor w d f.2).1
    have sw := sum_erase_add (((p.fiber v).erase v).erase u) p.cost
      (mem_erase.mpr ⟨f.1,mem_erase.mpr ⟨f.2,d⟩⟩)
    omega
  have eq : p.cost v = 1 := by omega
  obtain ⟨c,d⟩ := p.small _ a.1.1 v a.1.2.1 a.1.2.2 eq (by
    intro w j l
    have f := p.linked l (p.J.symm j) a.1.2.2
    exact (only w (mem_filter.mpr ⟨mem_univ _,f.trans (p.fixed a)⟩)).resolve_right j.ne.symm)
  apply complete _ (d.trans (by omega)) (by rw [c];exact empty_subset _)
  intro w r
  rcases only w r with rfl|rfl
  · exact subset_union_left
  exact subset_union_right

theorem project : 4 * gamma (closed p.J) p.R ≤ ∑ u, p.cost u := by
  choose L cost serve using p.plan
  let M u := L (p.root u) u
  have ok k v (a : v ∈ p.R) : ∃ z, k ∈ M z ∧ closed p.J z v := by
    by_cases n : ∃ u, p.J.Adj v u ∧ k ∈ p.keep u
    · obtain ⟨u,j,h⟩ := n
      exact ⟨u,(serve _ _ (p.member u)).1 h,.inr (p.J.symm j)⟩
    obtain ⟨u,t,b,c⟩ := (serve _ _ (p.member v)).2 k (mem_filter.mpr
      ⟨mem_univ _,a,fun u j h => n ⟨u,j,h⟩⟩)
    exact ⟨u,by unfold M;rw [p.inside t];exact b,c⟩
  refine (countPalettes p.R M ok).trans ?_
  rw [← sum_fiberwise (g := p.root) univ (fun u => (M u).card),← sum_fiberwise univ p.root p.cost]
  apply monoSum
  intro v _
  refine le_trans (le_of_eq ?_) (cost v)
  apply sum_congr rfl
  intro u t
  unfold M;rw [p.inside t]
end Rule
end
end Relative.Packets
