import Relative.ClosedBlocks
import Relative.StarRows
namespace Relative.Saturation
open Finset TwoPlan
open scoped Classical
noncomputable section

theorem partitionScheme {Y : Type} [Fintype Y] {F : Frame Y} (h : Saturated F)
    (size : (isolated F).card = 2) {strong : Prop} {d : Y → Bool}
    (s : SplitActive.Allowed (active F) F strong d) (cross : SplitActive.Cross (active F) F d) :
    ∃ scheme : Scheme F, strong → ∀ i, ∃ x, scheme.c x = A i ∧
      ∀ y, scheme.c y = A i → y ∈ F.1 x := by
  let e : Bool ≃ isolated F := Fintype.equivOfCardEq (by rw [Fintype.card_coe,size];decide)
  let c (x : Y) := if t : x ∈ isolated F then X (e.symm ⟨x,t⟩) else A (d x)
  have center i x : c x = A i ↔ x ∈ active F ∧ d x = i := by
    unfold c
    split
    next a => simp [active,a,A,X]
    next a => simp [active,a,A]
  have pt j x : c x = X j ↔ x = (e j).val := by
    constructor
    · unfold c
      split
      next t =>
        intro a
        have eq : e.symm ⟨x,t⟩ = j := congrArg Prod.snd a
        rw [← eq,e.apply_symm_apply]
      simp [A,X]
    rintro rfl
    simp [c,(e j).property]
  have sp : ∀ k, ∃ t ∈ F.2, Absorb.Full c k t := by
    rintro ⟨_|_,i⟩
    · exact ⟨_,h.1.2.2.1 (e i).val,fun x t => by rw [(pt i x).mp t]; exact h.1.1 _⟩
    obtain ⟨t,a,b,_⟩ := s i
    exact ⟨t,a,fun x l => b x ((center _ x).mp l).1 ((center _ x).mp l).2⟩
  have opp : ∀ i x, c x = A i → ∃ y, c y = A (!i) ∧ y ∉ F.1 x := by
    intro i x q
    obtain ⟨l,rfl⟩ := (center _ _).mp q
    obtain ⟨y,t,b,z⟩ := cross _ l
    exact ⟨_,(center _ _).mpr ⟨t,Run.flip b⟩,z⟩
  have closedBlock j x (t : c x = X j) y : y ∈ F.1 x ↔ c y = X j := by
    rw [(pt _ _).mp t,iso _ (e j).property,mem_singleton,pt]
  let scheme : Scheme F := ⟨c,h.1,sp,closedBlock,opp⟩
  refine ⟨scheme,?_⟩
  intro strong' i
  obtain ⟨t,_,w,g⟩ := s i
  obtain ⟨x,a,b,q⟩ := g strong'
  refine ⟨x,(center _ _).mpr ⟨a,b⟩,?_⟩
  intro y j
  rw [q]
  exact w y ((center _ _).mp j).1 ((center _ _).mp j).2

theorem twoCenters {Y : Type} [Fintype Y] {F : Frame Y} (h : Saturated F)
    (size : (isolated F).card = 2) {D f} (m : Layout F D f) (n : D.card = 2) :
    (sys F h.1).Bound 4 := by
  obtain ⟨d,s,cross⟩ := SplitActive.strong h.1 size m n
  obtain ⟨scheme,t⟩ := partitionScheme h size s cross
  exact Run.product scheme (t trivial)

/-- The two-isolate theorem does not require two real centers, any
bound on the number of other targets, or a restriction on the partner. -/
theorem twoIsolates {Y : Type} [Fintype Y] {F : Frame Y} (h : Saturated F)
    (size : (isolated F).card = 2) : (sys F h.1).Bound 4 := by
  obtain ⟨_,s,cross⟩ := SplitActive.weak h size
  obtain ⟨scheme,_⟩ := partitionScheme h size s cross
  exact Run.productAll scheme

theorem twoReal {Y : Type} [Fintype Y] {F : Frame Y} (h : Saturated F)
    (size : (isolated F).card = 2)
    (cover : ∃ p q, ∀ x ∈ active F, x ∈ F.1 p ∨ x ∈ F.1 q) :
    (sys F h.1).Bound 4 := by
  obtain ⟨D,f,m⟩ := layout h.1
  apply twoCenters h size m
  obtain ⟨p,q,c⟩ := cover
  have off x y (a : x ∈ active F) (b : x ∈ F.1 y) : y ∈ active F := by
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,fun t => ?_⟩
    rw [iso _ t,mem_singleton] at b
    exact (mem_sdiff.mp a).2 (b.symm ▸ t)
  have ub := m.2.2.1 ({p,q} ∩ active F) inter_subset_right (by
    intro x t
    rcases c _ t with u|u
    · exact ⟨p,mem_inter.mpr ⟨by simp,off _ _ t u⟩,u⟩
    exact ⟨q,mem_inter.mpr ⟨by simp,off _ _ t u⟩,u⟩)
  have d := (ub.trans (card_le_card inter_subset_left)).trans card_le_two
  have l := (layoutSize h.1 m).1
  omega
end
end Relative.Saturation
