import Relative.PrivateRows
namespace Relative.SplitActive
open Finset Saturation
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X}

section
variable (U : Finset X)
/-- A block is supported either by an internal center or by any supplier. -/
def Allowed (F : Frame X) (strong : Prop) (c : X → Bool) :=
  ∀ k, ∃ s ∈ F.2, (∀ x ∈ U, c x = k → x ∈ s) ∧
    (strong → ∃ x ∈ U, c x = k ∧ F.1 x = s)

def mono (F : Frame X) (c : X → Bool) := (U ×ˢ U).filter fun t =>
  c t.1 = c t.2 ∧ t.1 ∉ F.1 t.2

def Cross (F : Frame X) (c : X → Bool) :=
  ∀ x ∈ U, ∃ y ∈ U, c y ≠ c x ∧ y ∉ F.1 x

omit [Fintype X] in
theorem separate (h : Valid F) (no : ∀ x ∈ U, ∃ z ∈ U, z ∉ F.1 x)
    {strong : Prop} (seed : ∃ c, Allowed U F strong c) :
    ∃ c, Allowed U F strong c ∧ Cross U F c := by
  obtain ⟨c,a,best⟩ := Stock.minimize (Allowed U F strong) (fun d => (mono U F d).card) seed
  refine ⟨c,a,?_⟩
  intro x u
  by_contra! all
  obtain ⟨z,m,n⟩ := no _ u
  have same : c z = c x := by_contra fun q => n (all _ m q)
  let d (y) := if y = x then !(c x) else c y
  have eq : d x ≠ c x := by simp [d]
  have old (y) (p : y ≠ x) : d y = c y := if_neg p
  have ok : Allowed U F strong d := by
    intro k
    by_cases b : d x = k
    · subst k
      refine ⟨_,h.2.2.1 x,?_,fun _ => ⟨x,u,rfl,rfl⟩⟩
      intro i t e
      by_cases l : i = x
      · exact l.symm ▸ h.1 _
      exact all _ t (by rwa [← old i l,e])
    have r : c x = k := by
      simp [d] at b
      exact b
    obtain ⟨s,p,q,t⟩ := a k
    refine ⟨s,p,fun i w e => q _ w (by rwa [← old i (fun f => b (f ▸ e))]),?_⟩
    intro v
    obtain ⟨i,w,e,f⟩ := t v
    have l : i ≠ x := by
      intro j
      subst i
      exact n (f.symm ▸ q _ m (same.trans r))
    exact ⟨_,w,(old _ l).trans e,f⟩
  have less : mono U F d ⊂ mono U F c := by
    constructor
    · rintro ⟨i,j⟩ p
      obtain ⟨t,e,n'⟩ := mem_filter.mp p
      obtain ⟨i',j'⟩ := mem_product.mp t
      change d i = d j at e
      change i ∉ F.1 j at n'
      by_cases l : i = x
      · subst i
        have r : j ≠ x := fun f => n' (by rw [f];exact h.1 _)
        exact (n' (h.2.1 _ _ (all _ j' (by rw [← old j r,← e];exact eq)))).elim
      by_cases r : j = x
      · subst j
        exact (n' (all _ i' (by rw [← old i l,e];exact eq))).elim
      exact mem_filter.mpr ⟨t,(old i l).symm.trans (e.trans (old j r)),n'⟩
    · intro sub
      have r : z ≠ x := fun f => n (f.symm ▸ h.1 _)
      have t := (mem_filter.mp (sub (show (z,x) ∈ mono U F c from
        mem_filter.mpr ⟨mem_product.mpr ⟨m,u⟩,same,n⟩))).2.1
      exact eq (t.symm.trans ((old z r).trans same))
  exact (not_lt_of_ge (best d ok)) (card_lt_card less)

end
theorem miss (h : Valid F) (a : (isolated F).card = 2) (x : X) :
    ∃ z ∈ active F, z ∉ F.1 x := by
  by_contra! g
  have l := h.2.2.2 (insert (F.1 x) ((isolated F).image F.1)) (by
    apply insert_subset (h.2.2.1 _)
    intro s m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact h.2.2.1 _) (by
    intro z _
    by_cases t : z ∈ isolated F
    · exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ t),h.1 _⟩
    exact ⟨_,mem_insert_self ..,g _ (by simp [active,t])⟩)
  have t := card_insert_le (F.1 x) ((isolated F).image F.1)
  have e := card_image_le (s := isolated F) (f := F.1)
  omega

theorem weak (h : Saturated F) (a : (isolated F).card = 2) :
    ∃ c, Allowed (active F) F False c ∧ Cross (active F) F c := by
  apply separate (active F) h.1 (fun i _ => miss h.1 a i)
  obtain ⟨s,p,n,g⟩ := (twoIsolated h a).2
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp n
  refine ⟨fun i => decide (i ∈ x),?_⟩
  rintro (_|_)
  · refine ⟨y,p (by simp),?_,by simp⟩
    intro i t e
    obtain ⟨z,u,q⟩ := g i (mem_sdiff.mp t).2
    simp at u e
    rcases u with rfl|rfl
    · contradiction
    exact q
  exact ⟨x,p (by simp),fun i _ t => of_decide_eq_true t,by simp⟩

theorem strong (h : Valid F) (a : (isolated F).card = 2)
    {D f} (m : Layout F D f) (n : D.card = 2) :
    ∃ c, Allowed (active F) F True c ∧ Cross (active F) F c := by
  apply separate (active F) h (fun i _ => miss h a i)
  obtain ⟨x,y,j,rfl⟩ := card_eq_two.mp n
  let c (i) := decide (i = x ∨ i ≠ y ∧ i ∈ F.1 x)
  refine ⟨c,?_⟩
  rintro (_|_)
  · refine ⟨_,h.2.2.1 y,?_,fun _ => ⟨y,m.1 (by simp),by simp [c,j.symm],rfl⟩⟩
    intro i t e
    by_cases l : i = y
    · rw [l];exact h.1 _
    obtain ⟨z,u,q⟩ := m.2.1 i t
    simp at u
    rcases u with rfl|rfl
    · simp [c,l,q] at e
    exact q
  refine ⟨_,h.2.2.1 x,?_,fun _ => ⟨x,m.1 (by simp),by simp [c],rfl⟩⟩
  intro i _ e
  rcases of_decide_eq_true e with rfl|q
  · exact h.1 _
  exact q.2
end
end Relative.SplitActive
