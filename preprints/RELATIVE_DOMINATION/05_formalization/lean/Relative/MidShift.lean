import Relative.MidForce
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

namespace Position
variable {k : Idx} (p : Position F x k)

theorem blueByTest (n : ¬ (sys F p.h.1).Bound 4) (i : I) (a : Label)
    (only : ∀ j, a j = 3 → j = i) (ok : Test (matrix k) a) : p.blue i := by
  refine mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (p.e i).property).1,?_⟩
  intro r
  apply n
  rw [← p.eq] at ok
  refine guarded p.h.1 (liftTest p.e a p.iso p.h.1 ?_ ok)
  intro j m
  rw [only j m]
  exact (mem_filter.mp r).2.2

/-- A missing edge with one supported direction forces a supplier
for all tail rows outside the reverse enlargement. -/
theorem spill {P : I → Prop} (bound : ∀ t, p.key t → P t)
    (i j a b : I) (e : matrix k i j = false) (u : p.add i j)
    (cut : ∀ t, t = b ∨ matrix k a t = true → ¬ P t ∧ t ≠ i ∧ matrix k j t = false) :
    p.add a b := by
  have away (d : I) : x ∉ F.1 (p.r d) := by
    intro v
    have w := p.h.1.2.1 _ _ v
    rw [p.iso,mem_singleton] at w
    exact (mem_erase.mp (p.e d).property).1 w
  have miss : x ∉ insert (p.r i) (F.1 (p.r j)) := by
    intro v
    exact away j ((mem_insert.mp v).resolve_left
      (fun h => (mem_erase.mp (p.e i).property).1 h.symm))
  obtain ⟨s,l,f⟩ := fillTail p.h miss (p.mismatch i j e u)
  apply down p.h l
  intro y m
  have ne : y ≠ x := by
    rintro rfl
    exact away a ((mem_insert.mp m).resolve_left
      (fun h => (mem_erase.mp (p.e b).property).1 h.symm))
  obtain ⟨t,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨ne,mem_univ _⟩)
  obtain ⟨q,d,z⟩ := cut t ((mem_insert.mp m).imp
    (fun h => p.e.injective (Subtype.ext h)) (p.mat a t).mp)
  have blueT : p.blue t :=
    mem_filter.mpr ⟨mem_univ _,ne,fun r => q (bound t r)⟩
  refine (mem_union.mp (f blueT)).resolve_left ?_
  intro h
  have w := (p.mat j t).mp ((mem_insert.mp h).resolve_left
    (fun r => d (p.e.injective (Subtype.ext r))))
  exact Bool.noConfusion (z.symm.trans w)

theorem incompatible {P : I → Prop} (bound : ∀ t, p.key t → P t)
    (i j : I) (e : matrix k i j = false)
    (a : ∀ t, P t → t ≠ j → matrix k i t = true)
    (b : ∀ t, P t → t ≠ i → matrix k j t = true) (u : p.key i) (v : p.key j) : False := by
  apply p.mismatch i j e
  · refine p.enlarge i j i v (fun t r => a t (bound t r)) ?_
    exact fun _ h => h.elim Or.inr Or.inl
  · refine p.enlarge j i j u (fun t r => b t (bound t r)) ?_
    exact fun _ h => h.elim Or.inr Or.inl

end Position

theorem shift1 (p : Position F x 1) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t0 := p.blueByTest n 0 (Eight.v 3 0 0 0 1 2 1 2) (by decide) (by decide +kernel)
  have t1 := p.blueByTest n 1 (Eight.v 0 3 0 0 1 2 1 2) (by decide) (by decide +kernel)
  have t2 := p.blueByTest n 2 (Eight.v 0 0 3 0 1 2 1 2) (by decide) (by decide +kernel)
  have t3 := p.blueByTest n 3 (Eight.v 0 0 0 3 1 2 1 2) (by decide) (by decide +kernel)
  have t6 := p.blueByTest n 6 (Eight.v 0 1 0 1 2 2 3 2) (by decide) (by decide +kernel)
  have t7 := p.blueByTest n 7 (Eight.v 0 1 0 1 2 2 2 3) (by decide) (by decide +kernel)
  have choice (j) (v : p.key j) : j = 4 ∨ j = 5 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · decide
    · decide
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  apply p.mismatch 0 3 (by decide +kernel)
  · exact p.spill choice 6 5 0 3 (by decide +kernel)
      (p.direct 6 5 4 (by decide +kernel)) (by decide +kernel)
  · exact p.spill choice 6 5 3 0 (by decide +kernel)
      (p.direct 6 5 4 (by decide +kernel)) (by decide +kernel)

theorem shift2 (p : Position F x 2) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t0 := p.blueByTest n 0 (Eight.v 3 0 0 0 1 2 1 2) (by decide) (by decide +kernel)
  have t1 := p.blueByTest n 1 (Eight.v 0 3 0 0 1 2 1 2) (by decide) (by decide +kernel)
  have t2 := p.blueByTest n 2 (Eight.v 0 0 3 0 1 2 1 2) (by decide) (by decide +kernel)
  have t3 := p.blueByTest n 3 (Eight.v 0 0 0 3 1 2 1 2) (by decide) (by decide +kernel)
  have t4 := p.blueByTest n 4 (Eight.v 0 1 0 1 3 2 2 2) (by decide) (by decide +kernel)
  have t5 := p.blueByTest n 5 (Eight.v 0 1 0 1 2 3 2 2) (by decide) (by decide +kernel)
  have t6 := p.blueByTest n 6 (Eight.v 0 1 0 1 2 2 3 2) (by decide) (by decide +kernel)
  have t7 := p.blueByTest n 7 (Eight.v 0 1 0 1 2 2 2 3) (by decide) (by decide +kernel)
  have choice (j) (v : p.key j) : False := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · exact (p.disj t1 v).elim
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,_⟩ := p.another 0
  exact choice j v

theorem shift13 (p : Position F x 13) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t3 := p.blueByTest n 3 (Eight.v 0 0 1 3 2 0 1 2) (by decide) (by decide +kernel)
  have t5 := p.blueByTest n 5 (Eight.v 0 0 1 0 2 3 1 2) (by decide) (by decide +kernel)
  have t6 := p.blueByTest n 6 (Eight.v 0 1 0 0 2 1 3 2) (by decide) (by decide +kernel)
  have t7 := p.blueByTest n 7 (Eight.v 0 1 2 0 1 1 2 3) (by decide) (by decide +kernel)
  have choice (j) (v : p.key j) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact (p.disj t3 v).elim
    · decide
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  have f04 := p.incompatible choice 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f12 := p.incompatible choice 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f01 (u : p.key 0) (v : p.key 1) : False := by
    have pair (a) (h : p.key a) : a = 0 ∨ a = 1 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact (f12 v h).elim
      · exact (f04 u h).elim
    apply p.mismatch 6 7 (by decide +kernel)
    · exact p.spill pair 3 1 6 7 (by decide +kernel)
        (p.direct 3 1 0 (by decide +kernel)) (by decide +kernel)
    · exact p.spill pair 5 0 7 6 (by decide +kernel)
        (p.direct 5 0 1 (by decide +kernel)) (by decide +kernel)
  have f02 (u : p.key 0) (v : p.key 2) : False := by
    have pair (a) (h : p.key a) : a = 0 ∨ a = 2 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · decide
      · exact (f12 h v).elim
      · decide
      · exact (f04 u h).elim
    apply p.mismatch 5 7 (by decide +kernel)
    · exact p.spill pair 3 2 5 7 (by decide +kernel)
        (p.direct 3 2 0 (by decide +kernel)) (by decide +kernel)
    · exact p.spill pair 6 0 7 5 (by decide +kernel)
        (p.direct 6 0 2 (by decide +kernel)) (by decide +kernel)
  have f14 (u : p.key 1) (v : p.key 4) : False := by
    have pair (a) (h : p.key a) : a = 1 ∨ a = 4 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · exact (f04 h v).elim
      · decide
      · exact (f12 u h).elim
      · decide
    apply p.mismatch 3 6 (by decide +kernel)
    · exact p.spill pair 5 4 3 6 (by decide +kernel)
        (p.direct 5 4 1 (by decide +kernel)) (by decide +kernel)
    · exact p.spill pair 7 1 6 3 (by decide +kernel)
        (p.direct 7 1 4 (by decide +kernel)) (by decide +kernel)
  have f24 (u : p.key 2) (v : p.key 4) : False := by
    have pair (a) (h : p.key a) : a = 2 ∨ a = 4 := by
      rcases choice a h with rfl|rfl|rfl|rfl
      · exact (f04 h v).elim
      · exact (f12 h u).elim
      · decide
      · decide
    apply p.mismatch 3 5 (by decide +kernel)
    · exact p.spill pair 6 4 3 5 (by decide +kernel)
        (p.direct 6 4 2 (by decide +kernel)) (by decide +kernel)
    · exact p.spill pair 7 2 5 3 (by decide +kernel)
        (p.direct 7 2 4 (by decide +kernel)) (by decide +kernel)
  obtain ⟨i,u,_⟩ := p.another 0
  obtain ⟨j,v,d⟩ := p.another i
  rcases choice i u with rfl|rfl|rfl|rfl <;> rcases choice j v with rfl|rfl|rfl|rfl
  · exact d rfl
  · exact f01 u v
  · exact f02 u v
  · exact f04 u v
  · exact f01 v u
  · exact d rfl
  · exact f12 u v
  · exact f14 u v
  · exact f02 v u
  · exact f12 v u
  · exact d rfl
  · exact f24 u v
  · exact f04 v u
  · exact f14 v u
  · exact f24 v u
  · exact d rfl

theorem shift58 (p : Position F x 58) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t2 := p.blueByTest n 2 (Eight.v 0 1 3 0 2 0 1 2) (by decide) (by decide +kernel)
  have t3 := p.blueByTest n 3 (Eight.v 0 1 0 3 2 0 1 2) (by decide) (by decide +kernel)
  have t4 := p.fromRows 4 1 5 (by decide +kernel)
  have t6 := p.fromRows 6 0 5 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  have t0 := p.fromPair 0 5 t4 t6 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · exact (p.disj t2 v).elim
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  exact d (choice j v)

theorem shift67 (p : Position F x 67) : (sys F p.h.1).Bound 4 := by
  by_contra n
  have t3 := p.blueByTest n 3 (Eight.v 0 1 2 3 0 0 1 2) (by decide) (by decide +kernel)
  have t4 := p.blueByTest n 4 (Eight.v 0 1 2 0 3 0 1 2) (by decide) (by decide +kernel)
  have t6 := p.fromRows 6 0 2 (by decide +kernel)
  have t7 := p.fromRows 7 0 1 (by decide +kernel)
  have t0 := p.fromPair 0 5 t6 t7 (by decide +kernel)
  have t5 := p.fromPair 5 0 t6 t7 (by decide +kernel)
  have choice (j) (v : p.key j) : j = 1 ∨ j = 2 := by
    have w : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
    rcases w j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p.disj t0 v).elim
    · decide
    · decide
    · exact (p.disj t3 v).elim
    · exact (p.disj t4 v).elim
    · exact (p.disj t5 v).elim
    · exact (p.disj t6 v).elim
    · exact (p.disj t7 v).elim
  obtain ⟨j,v,d⟩ := p.another 1
  obtain ⟨i,u,e⟩ := p.another 2
  have a := (choice i u).resolve_right e
  have b := (choice j v).resolve_left d
  subst i
  subst j
  exact p.incompatible choice 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) u v

end
end Relative.Packets.Middle
