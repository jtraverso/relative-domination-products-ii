import Relative.FlexData
import Relative.RingNear
namespace Relative.Packets
open Finset Saturation ShapeTree Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {x : X}
namespace ReserveKit.Choice
open Wheel
variable {p : ReserveKit F x} {D : Stock X (Finset X)} (P : Choice p D) {v u : D.H}
variable (m : D.Minimal (sys F p.h) 4)

include m in
theorem inactive (g : v ∈ D.R) : x ∉ D.A v := by
  intro a
  obtain ⟨i,t,n,_⟩ := Stock.privateReal m v g x a
  exact n (mem_singleton.mp (p.iso ▸ (show i ∈ F.1 x from t)))

include m in
theorem source {k} (b : k ∈ P.need v) {y} (f : p.c y = k)
    (n : ¬ horizontal F D v y) : ∃ u, D.J.Adj v u ∧ y ∈ D.A u ∧ p.c y ∉ P.hold u := by
  obtain ⟨r,d⟩ := P.targets b
  rcases m.bad.1 v r y with ⟨i,a,t⟩|⟨s,a,t⟩|⟨u,j,a⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem F.1 a),t⟩).elim
  · exact (n ⟨_,mem_union_right _ (mem_filter.mpr ⟨a,t.1⟩),t.2⟩).elim
  exact ⟨u,j,a,f.symm ▸ d u j⟩

include m in
theorem pureLoss (z : ¬ ext D u) {y} (a : y ∈ D.A u) (d : p.c y ∉ P.hold u) :
    (((p.c y = 2 ∨ p.c y = p.c x) ∧ P.pick u) ∨ (p.c y = p.c x ∧ trim D u)) ∧ y ≠ x := by
  rw [hold,if_neg z] at d
  split at d
  · rename_i g
    have t := P.sub _ g
    have w := (t.2.2.2.2.1 y a).1
    have high := (show ∀ k : C, k ∉ ({0,1} : Finset C) → k = 2 ∨ k = 3 by decide) _ d
    refine ⟨.inl ⟨high.imp_right (fun eq => ?_),g⟩,fun b => inactive (p := p) m t.1 (b ▸ a)⟩
    exact eq.trans (p.high.resolve_left (fun r => w (p.complete r y eq))).symm
  split at d
  · rename_i g
    exact ⟨.inr ⟨by_contra fun n => d (mem_erase.mpr ⟨n,mem_image_of_mem _ a⟩),
      g⟩,fun b => inactive (p := p) m g.1 (b ▸ a)⟩
  exact (d (mem_image_of_mem _ a)).elim

include m in
theorem stableRow {y} (b : p.c y ∈ P.need v) (g : y = x ∨
    (p.secure y (p.c y) ∧ p.c y ≠ p.c x)) : horizontal F D v y := by
  by_contra n
  obtain ⟨u,e,a,d⟩ := P.source m b rfl n
  by_cases z : ext D u
  · rcases g with rfl|t
    · exact inactive (p := p) m (Stock.replace m u (D.B u) Subset.rfl z ∅ (by simp)).1 a
    rw [hold,if_pos z] at d
    exact d (mem_image_of_mem _ (mem_filter.mpr ⟨a,.inl t.1⟩))
  obtain ⟨q,f⟩ := P.pureLoss m z a d
  obtain ⟨w,l⟩ := g.resolve_left f
  rcases q with ⟨r,s⟩|⟨r,_⟩
  · have r := r.resolve_right l
    rw [r] at w
    exact (P.sub _ s).2.2.2.2.1 y a |>.2 r w
  exact l r

include m in
theorem needZ (b : 2 ∈ P.need v) (y) (r : p.marker y) : horizontal F D v y := by
  obtain ⟨e,g⟩ := p.key y r
  exact P.stableRow m (show p.c y ∈ P.need v by rw [e];exact b) g

include m in
theorem noX (z : ¬ ext D v) : p.c x ∉ P.need v := by
  intro b
  obtain ⟨i,a,t⟩ := emptyRow z (P.stableRow m b (.inl rfl))
  have e := mem_singleton.mp (show i ∈ ({x} : Finset X) from p.iso ▸ p.h.2.1 _ _ t)
  exact inactive (p := p) m (P.targets b).1 (e ▸ a)

include m in
theorem preserved (s : P.pick v) : P.need v ⊆ P.hold v := by
  have q := P.sub _ s
  intro k b
  rw [P.holds s]
  by_contra n
  have g : k = 2 ∨ k = 3 :=
    (show ∀ k : C, k ∉ ({0,1} : Finset C) → k = 2 ∨ k = 3 by decide) k n
  have t := P.noX m q.2.1
  rcases p.high with l|l
  · rw [l] at t
    have f := g.resolve_left (fun a => t (a ▸ b))
    subst k
    obtain ⟨i,o,u,v⟩ := p.top l
    have fixed := P.stableRow m (show p.c i ∈ P.need _ by rw [o];exact b)
      (.inr ⟨by rw [o];exact v,by rw [o,l];decide⟩)
    obtain ⟨j,r,d⟩ := emptyRow q.2.1 fixed
    exact (q.2.2.2.2.1 j r).1 (p.complete l j ((u _ (p.h.2.1 _ _ d)).trans o))
  rw [l] at t
  have f := g.resolve_right (fun a => t (a ▸ b))
  subst k
  obtain ⟨y,c,w⟩ := q.2.2.2.2.2
  have miss : ¬ horizontal F D v y := by
    intro r
    obtain ⟨i,j,d⟩ := emptyRow q.2.1 r
    exact w i j d
  obtain ⟨u,e,a,d⟩ := P.source m b c miss
  by_cases z : ext D u
  · rw [hold,if_pos z] at d
    exact d (mem_image_of_mem _ (mem_filter.mpr ⟨a,.inr ⟨⟨v,D.J.symm e,s⟩,c⟩⟩))
  rcases (P.pureLoss m z a d).1 with ⟨_,g⟩|⟨g,_⟩
  · exact P.sep l _ s _ e g
  exact absurd (c.symm.trans (g.trans l)) (by decide)

end ReserveKit.Choice
end
end Relative.Packets
