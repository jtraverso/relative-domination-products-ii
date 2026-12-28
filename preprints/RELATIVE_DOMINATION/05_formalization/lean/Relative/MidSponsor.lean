import Relative.MidShift
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option Elab.async false

/-- One class can use a supplier obtained from the reverse of a missing edge. -/
def sponsored (M : ShapeTree.M 8) (a : Label) (z : C) :=
  (∀ i, a i ≠ 3) ∧
  (∀ k, k ≠ 3 → (k = z ∨ ∃ i, ∀ j, a j = k → M i j = true) ∧
    ((∃ i, a i = k ∧ ∀ j, M i j = true → a j = k) ∨
      (∀ i, a i = k → ∀ j, a j = k → M i j = true))) ∧
  (∀ s ∈ allI.sublists, s.length < 4 → (flags M a s).length ≤ s.length)
instance (M : ShapeTree.M 8) (a : Label) (z : C) : Decidable (sponsored M a z) := by
  unfold sponsored
  infer_instance

open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

section
variable (e : I ≃ outside x) (a : Label) (z : C)

theorem pureSponsored (l : F.1 x = {x}) (h : Valid F)
    (ok : sponsored (ShapeTree.entries F e) a z) (S : Finset X) (small : S.card < 4)
    (active : ∀ i ∈ S, F.1 i ≠ {i}) :
    (S.image (tint e a) ∪ colors (tint e a) (S.image F.1)).card ≤ S.card := by
  let s := allI.filter fun i => decide ((e i).val ∈ S)
  have mem (i) : i ∈ s ↔ (e i).val ∈ S := by simp [s,lists.1 i]
  have row (y) (r : y ∈ S) : ∃ i ∈ s, (e i).val = y := by
    have d : y ≠ x := by rintro rfl; exact active _ r l
    obtain ⟨i,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    exact ⟨i,(mem i).mpr r,rfl⟩
  have bound : s.length ≤ S.card := by
    have eq : (s.toFinset.image (fun i => (e i).val)).card = s.length :=
      (card_image_of_injective _ (fun _ _ g => e.injective (Subtype.ext g))).trans
        (List.toFinset_card_of_nodup (List.Nodup.filter _ lists.2.1))
    exact eq.symm.le.trans (card_le_card (by
      intro y b
      obtain ⟨i,t,rfl⟩ := mem_image.mp b
      exact (mem i).mp (List.mem_toFinset.mp t)))
  have f := ok.2.2 s (List.mem_sublists.mpr List.filter_sublist) (bound.trans_lt small)
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro k b
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 k,decide_eq_true ?_⟩
  rcases mem_union.mp b with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(tintAt e a i).symm⟩
  have g := (mem_filter.mp t).2
  right
  constructor
  · rintro rfl
    obtain ⟨z,r,d⟩ := g x (tintX e a)
    obtain ⟨y,m,rfl⟩ := mem_image.mp r
    have ne := h.2.1 _ _ d
    rw [l,mem_singleton] at ne
    exact active y m (ne.symm ▸ l)
  intro j v
  obtain ⟨z,r,d⟩ := g _ ((tintAt e a j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,decide_eq_true d⟩

theorem liftSponsored (l : F.1 x = {x}) (h : Valid F)
    (s : Finset X) (m : s ∈ F.2) (sup : ∀ i, a i = z → (e i).val ∈ s)
    (ok : sponsored (ShapeTree.entries F e) a z) : Pattern F (tint e a) := by
  have back (y) (k : C) (b : tint e a y = k) (n : k ≠ 3) :
      ∃ j, (e j).val = y ∧ a j = k := by
    have d : y ≠ x := by rintro rfl;exact n (b.symm.trans (tintX e a))
    obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    exact ⟨j,rfl,(tintAt e a j).symm.trans b⟩
  refine ⟨?_,?_,pureSponsored e a z l h ok⟩
  · intro k
    by_cases n : k = 3
    · subst k
      refine ⟨_,h.2.2.1 x,?_⟩
      intro y b
      by_cases d : y = x
      · subst y; exact h.1 x
      obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
      rw [tintAt] at b
      exact (ok.1 j b).elim
    rcases (ok.2.1 k n).1 with eq|⟨i,t⟩
    · subst k
      refine ⟨s,m,?_⟩
      intro y b
      obtain ⟨j,rfl,r⟩ := back y z b n
      exact sup j r
    refine ⟨_,h.2.2.1 (e i).val,?_⟩
    intro y b
    obtain ⟨j,rfl,r⟩ := back y k b n
    exact of_decide_eq_true (t j r)
  intro k
  by_cases n : k = 3
  · subst k
    exact .inl ⟨x,tintX e a,fun y b => congrArg _ (mem_singleton.mp (l ▸ b))⟩
  rcases (ok.2.1 k n).2 with ⟨i,o,t⟩|t
  · refine .inl ⟨_,(tintAt e a i).trans o,?_⟩
    intro y b
    have d : y ≠ x := by
      rintro rfl
      have z := h.2.1 _ _ b
      rw [l,mem_singleton] at z
      exact (mem_erase.mp (e i).property).1 z
    obtain ⟨j,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    rw [tintAt,tintAt,o]
    exact t j (decide_eq_true b)
  right
  intro y b z q
  obtain ⟨i,rfl,r⟩ := back y k b n
  obtain ⟨j,rfl,s⟩ := back z k q n
  exact of_decide_eq_true (t i r j s)
end

namespace Position
variable {k : Idx} (p : Position F x k)
theorem sponsor {P : I → Prop} (bound : ∀ t, p.key t → P t)
    (i j : I) (e : matrix k i j = false) (u : p.add i j)
    (a : Label) (z : C)
    (cut : ∀ t, a t = z → ¬ P t ∧ t ≠ i ∧ matrix k j t = false)
    (ok : sponsored (matrix k) a z) : (sys F p.h.1).Bound 4 := by
  have miss : x ∉ insert (p.r i) (F.1 (p.r j)) := by
    intro v
    have w := p.h.1.2.1 _ _ ((mem_insert.mp v).resolve_left
      (fun h => (mem_erase.mp (p.e i).property).1 h.symm))
    rw [p.iso,mem_singleton] at w
    exact (mem_erase.mp (p.e j).property).1 w
  obtain ⟨s,l,f⟩ := fillTail p.h miss (p.mismatch i j e u)
  rw [← p.eq] at ok
  refine guarded p.h.1 (liftSponsored p.e a z p.iso p.h.1 s l ?_ ok)
  intro t r
  obtain ⟨q,d,w⟩ := cut t r
  have blueT : p.blue t :=
    mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (p.e t).property).1,fun h => q (bound t h)⟩
  refine (mem_union.mp (f blueT)).resolve_left ?_
  intro h
  have b := (p.mat j t).mp ((mem_insert.mp h).resolve_left
    (fun g => d (p.e.injective (Subtype.ext g))))
  exact Bool.noConfusion (w.symm.trans b)
end Position

theorem shift56 (p : Position F x 56) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t2 := p.blueByTest n 2 (Eight.v 0 1 3 0 2 0 1 2) (by decide) (by decide +kernel)
  have t3 := p.blueByTest n 3 (Eight.v 0 1 0 3 2 0 1 2) (by decide) (by decide +kernel)
  have t6 := p.fromRows 6 4 5 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  have f14 := p.incompatible choice 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have no : ¬ p.key 1 := by
    intro h
    have small (j) (r : p.key j) : j = 0 ∨ j = 1 := by
      rcases choice j r with t|t|t
      · exact .inl t
      · exact .inr t
      · subst j; exact (f14 h r).elim
    obtain ⟨j,r,d⟩ := p.another 1
    have eq := (small j r).resolve_right d
    subst j
    have can (t) (w : p.key t) (a : t ≠ 0) : matrix 56 5 t = true := by
      have eq := (small t w).resolve_left a
      subst t
      decide +kernel
    exact p.mismatch 2 3 (by decide +kernel)
      (p.enlarge 2 3 5 r can (by decide +kernel))
      (p.enlarge 3 2 5 r can (by decide +kernel))
  have pair (j) (r : p.key j) : j = 0 ∨ j = 4 := by
    rcases choice j r with t|t|t
    · exact .inl t
    · subst j; exact (no r).elim
    · exact .inr t
  obtain ⟨j,r,d⟩ := p.another 0
  have eq := (pair j r).resolve_left d
  subst j
  have add : p.add 2 4 := by
    refine p.enlarge 2 4 2 r ?_ (by decide +kernel)
    intro t w a
    have eq := (pair t w).resolve_right a
    subst t
    decide +kernel
  exact n (p.sponsor pair 2 4 (by decide +kernel) add
    (Eight.v 0 1 0 1 2 0 1 2) 1 (by decide +kernel) (by decide +kernel))

theorem shift141 (p : Position F x 141) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t4 := p.blueByTest n 4 (Eight.v 0 0 1 2 3 0 1 2) (by decide) (by decide +kernel)
  have t5 := p.blueByTest n 5 (Eight.v 0 0 1 2 0 3 1 2) (by decide) (by decide +kernel)
  have t6 := p.blueByTest n 6 (Eight.v 0 1 0 2 0 1 3 2) (by decide) (by decide +kernel)
  have t7 := p.blueByTest n 7 (Eight.v 0 1 2 0 0 1 2 3) (by decide) (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  have f23 := p.incompatible choice 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases y : p.key 3
  · have side (j) (r : p.key j) : j = 0 ∨ j = 1 ∨ j = 3 := by
      rcases choice j r with t|t|t|t
      · exact .inl t
      · exact .inr (.inl t)
      · subst j; exact (f23 r y).elim
      · exact .inr (.inr t)
    exact n (p.sponsor side 4 3 (by decide +kernel) (p.direct 4 3 0 (by decide +kernel))
      (Eight.v 0 2 1 2 0 1 1 2) 1 (by decide +kernel) (by decide +kernel))
  have side (j) (r : p.key j) : j = 0 ∨ j = 1 ∨ j = 2 := by
    rcases choice j r with t|t|t|t
    · exact .inl t
    · exact .inr (.inl t)
    · exact .inr (.inr t)
    · subst j; exact (y r).elim
  exact n (p.sponsor side 4 2 (by decide +kernel) (p.direct 4 2 0 (by decide +kernel))
    (Eight.v 0 1 1 2 0 2 1 2) 2 (by decide +kernel) (by decide +kernel))

end
end Relative.Packets.Middle
