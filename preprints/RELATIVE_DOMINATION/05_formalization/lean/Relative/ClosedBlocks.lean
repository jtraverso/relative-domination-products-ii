import Relative.StarRows
namespace Relative.Saturation
open Finset TwoPlan
open scoped Classical
noncomputable section
variable {Y : Type} {F : Frame Y}

/-- A supported region with no real edge leaving it. -/
def ClosedBlock (F : Frame Y) (Z : Finset Y) :=
  Z.Nonempty ∧ Z ∈ F.2 ∧ ∀ y ∈ Z, F.1 y ⊆ Z

theorem blockRow (h : Saturated F) {Z} (s : ClosedBlock F Z) {y} (t : y ∈ Z) :
    F.1 y = Z := by
  apply Subset.antisymm (s.2.2 _ t)
  intro x m
  exact edge h y x (down h s.2.1 (insert_subset m (s.2.2 _ t)))
    (down h s.2.1 (insert_subset t (s.2.2 _ m)))

variable [Fintype Y]
theorem twoBlocks (h : Saturated F) {P Q} (p : ClosedBlock F P)
    (q : ClosedBlock F Q) (e : Disjoint P Q) : (sys F h.1).Bound 4 := by
  have n : P ∪ Q ∉ F.2 := by
    obtain ⟨a,t⟩ := p.1
    obtain ⟨b,l⟩ := q.1
    intro u
    have m := edge h a b (down h u (by rw [blockRow h p t];exact insert_subset (mem_union_right _ l) subset_union_left)) (down h u (by
        rw [blockRow h q l];exact insert_subset (mem_union_left _ t) subset_union_right))
    exact disjoint_left.mp e (p.2.2 a t m) l
  let U := univ \ (P ∪ Q)
  obtain ⟨rank,S,sub,size,g⟩ := two h n (pairs h.1 p.2.1 q.2.1)
  have no y (_t : y ∈ U) : ∃ z ∈ U, z ∉ F.1 y := by
    by_contra! cover
    have low := rank {F.1 y} (singleton_subset_iff.mpr (h.1.2.2.1 _))
      (fun x t => ⟨_,mem_singleton_self _,cover x (mem_sdiff.mpr ⟨mem_univ _,t⟩)⟩)
    rw [card_singleton] at low
    contradiction
  have init : ∃ c, SplitActive.Allowed U F False c := by
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp size
    refine ⟨fun i => decide (i ∈ x),?_⟩
    rintro (_|_)
    · refine ⟨y,sub (by simp),?_,by simp⟩
      intro i t a
      obtain ⟨z,u,b⟩ := g i (mem_sdiff.mp t).2
      simp at u a
      rcases u with rfl|rfl
      · contradiction
      exact b
    exact ⟨x,sub (by simp),fun i _ t => of_decide_eq_true t,by simp⟩
  obtain ⟨d,s,cross⟩ := SplitActive.separate U h.1 no init
  let c (x : Y) := if x ∈ P then X true else if x ∈ Q then X false else A (d x)
  have p1 x : c x = X true ↔ x ∈ P := by
    by_cases t : x ∈ P
    · simp [c,t]
    by_cases l : x ∈ Q <;> simp [c,t,l,X,A]
  have p2 x : c x = X false ↔ x ∈ Q := by
    by_cases t : x ∈ P
    · simp [c,t,disjoint_left.mp e t,X]
    by_cases l : x ∈ Q <;> simp [c,t,l,X,A]
  have a1 x i : c x = A i ↔ x ∈ U ∧ d x = i := by
    by_cases t : x ∈ P <;> by_cases l : x ∈ Q <;> simp [c,t,l,U,X,A]
  have supply : ∀ k, ∃ z ∈ F.2, Absorb.Full c k z := by
    rintro ⟨_|_,j⟩
    · cases j
      · exact ⟨_,q.2.1,fun y => (p2 y).mp⟩
      exact ⟨_,p.2.1,fun y => (p1 y).mp⟩
    obtain ⟨z,m,b,_⟩ := s j
    exact ⟨z,m,fun y t => b y ((a1 y _).mp t).1 ((a1 y _).mp t).2⟩
  have cb : ∀ j x, c x = X j → ∀ y, y ∈ F.1 x ↔ c y = X j := by
    rintro (_|_) x t y
    · rw [blockRow h q ((p2 x).mp t),p2]
    rw [blockRow h p ((p1 x).mp t),p1]
  have other : ∀ i x, c x = A i → ∃ y, c y = A (!i) ∧ y ∉ F.1 x := by
    intro i x t
    obtain ⟨a,rfl⟩ := (a1 x i).mp t
    obtain ⟨y,b,v,w⟩ := cross x a
    exact ⟨_,(a1 _ _).mpr ⟨b,Run.flip v⟩,w⟩
  exact Run.productAll (F := F) ⟨c,h.1,supply,cb,other⟩

theorem cutBlock (h : Saturated F) {x} (l : x ∈ isolated F)
    {Z} (n : x ∉ Z) (a : ClosedBlock F Z) : (sys F h.1).Bound 4 :=
  twoBlocks h (P := {x}) ⟨singleton_nonempty _,singles h x,by
    intro i m;rw [mem_singleton] at m;rw [m,iso _ l]⟩ a (disjoint_singleton_left.mpr n)
end
end Relative.Saturation
