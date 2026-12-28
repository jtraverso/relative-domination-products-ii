import Relative.MidLift
namespace Relative.Packets.Middle.Position
open Finset ShapeTree Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}
variable {k : Idx} {allow : I → Bool} (p : Position F x k) (c : J → C)

theorem realizeBase (red : ∀ i, allow i = true → p.key i) (z : J) (q : localTest k allow c z)
    (taboo : ∀ s ∈ F.2, p.v z ∈ s → ¬ Full (p.color c) 3 s) : (sys F p.h.1).Bound 4 := by
  have pureOK := p.pure c z q
  obtain ⟨hi,res,sup,guard,_,key,sep⟩ := q
  have l := p.h.1.2.2.1
  have fill (t r) (w : ∀ y, c y = t → contact k r y = true) :
      Full (p.color c) t (F.1 (p.v r)) := by
    intro y m
    obtain ⟨u,rfl⟩ := p.all y
    rw [p.atV] at m
    exact (p.adj _ _).mpr (w u m)
  have anchor (t) (d : t ≠ c none) :
      (∃ y, p.color c y = t ∧ inside F (p.color c) y ∧ Full (p.color c) t (F.1 y)) ∨
      (t ≠ 3 ∧ ∀ y, p.color c y = t → Full (p.color c) t (F.1 y)) := by
    rcases guard t d with ⟨r,u,w⟩|⟨u,w⟩
    · refine .inl ⟨_,(p.atV c r).trans u,?_,fill t r (fun y => (w y).mpr)⟩
      intro y m
      obtain ⟨s,rfl⟩ := p.all y
      rw [p.atV,p.atV,u]
      exact (w s).mp ((p.adj _ _).mp m)
    refine .inr ⟨u,?_⟩
    intro y m
    obtain ⟨s,rfl⟩ := p.all y
    rw [p.atV] at m
    exact fill t s (w s m)
  refine Flex.bound (F:=F) (x:=x)
    ⟨p.h.1,p.iso,p.color c,?_,?_,?_,?_,?_,pureOK,p.v z,?_,taboo,?_⟩
  · rw [p.atX];exact hi
  · rw [p.atX]
    intro d y m
    obtain ⟨s,rfl⟩ := p.all y
    rw [p.atV] at m
    rw [res d s m];rfl
  · intro t
    rcases sup t with ⟨r,w⟩|⟨r,u,w⟩
    · exact ⟨_,l _,fill t r w⟩
    refine ⟨_,(mem_filter.mp (red r u)).2.2,?_⟩
    intro y m
    obtain ⟨s,rfl⟩ := p.all y
    rw [p.atV] at m
    rcases w s m with rfl|rfl
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_singleton_self _)
  · intro t d
    rw [p.atX] at d
    exact (anchor t d).imp_right And.right
  · rw [p.atX]
    intro e
    exact (anchor 3 (by rw [e];decide)).resolve_right (fun h => h.1 rfl)
  · exact ⟨(p.atV c z).trans key.1,key.2.imp (fun e => by rw [e];rfl) (fill 2 z)⟩
  intro y m
  obtain ⟨s,rfl⟩ := p.all y
  rw [p.atV] at m
  obtain ⟨u,w⟩ := sep s m
  refine ⟨by rw [p.adj,u];decide,?_⟩
  intro y h
  obtain ⟨v,rfl⟩ := p.all y
  rw [p.atV] at h
  rw [p.adj,w v h];decide

theorem realize (red : ∀ i, allow i = true → p.key i) (z : J) (q : audit k allow c z) :
    (sys F p.h.1).Bound 4 := by
  obtain ⟨q,i,j,cov⟩ := q
  have l := p.h.1.2.2.1
  apply p.realizeBase c red z q
  · intro s a b f
    have r := p.h.1.2.2.2 {s,F.1 (p.v i),F.1 (p.v j)}
      (insert_subset a (insert_subset (l _) (singleton_subset_iff.mpr (l _)))) (by
        intro y _
        obtain ⟨u,rfl⟩ := p.all y
        rcases cov u with rfl|h|h|h
        · exact ⟨_,mem_insert_self ..,b⟩
        · exact ⟨_,mem_insert_self ..,f _ ((p.atV c _).trans h)⟩
        · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),(p.adj _ _).mpr h⟩
        exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),(p.adj _ _).mpr h⟩)
    exact absurd (r.trans card_le_three) (by decide)

theorem shield {i : I} (b : p.blue i) (d : c none = 3)
    (q : localTest k free c (some i)) : (sys F p.h.1).Bound 4 := by
  apply p.realizeBase c (fun _ a => Bool.noConfusion a) _ q
  intro s a u f
  exact disjoint_left.mp (avoids p.h a (f x ((p.atX c).trans d))) u b
end
end Relative.Packets.Middle.Position
