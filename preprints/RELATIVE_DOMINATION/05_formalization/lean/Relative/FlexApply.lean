import Relative.FlexLift
namespace Relative.Packets.Duo.Case
open Finset ShapeTree Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}
variable {k : Idx} {a b : I} (p : Case F x k a b) (c : J → C)

theorem realize (z : J) (q : audit k a b c z) : (sys F p.h.sat.1).Bound 4 := by
  have pureOK := p.pure c z q
  obtain ⟨hi,res,sup,guard,_,key,⟨i,j,cov⟩,sep⟩ := q
  have l := p.h.sat.1.2.2.1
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
    ⟨p.h.sat.1,p.h.single,p.color c,?_,?_,?_,?_,?_,pureOK,p.v z,?_,?_,?_⟩
  · rw [p.atX];exact hi
  · rw [p.atX]
    intro d y m
    obtain ⟨s,rfl⟩ := p.all y
    rw [p.atV] at m
    rw [res d s m];rfl
  · intro t
    rcases sup t with ⟨r,w⟩|⟨r,u,v,w⟩
    · exact ⟨_,l _,fill t r w⟩
    refine ⟨_,p.red r u v,?_⟩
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
  · intro s a b f
    have r := p.h.sat.1.2.2.2 {s,F.1 (p.v i),F.1 (p.v j)}
      (insert_subset a (insert_subset (l _) (singleton_subset_iff.mpr (l _)))) (by
        intro y _
        obtain ⟨u,rfl⟩ := p.all y
        rcases cov u with rfl|h|h|h
        · exact ⟨_,mem_insert_self ..,b⟩
        · exact ⟨_,mem_insert_self ..,f _ ((p.atV c _).trans h)⟩
        · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),(p.adj _ _).mpr h⟩
        exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),(p.adj _ _).mpr h⟩)
    exact absurd (r.trans card_le_three) (by decide)
  intro y m
  obtain ⟨s,rfl⟩ := p.all y
  rw [p.atV] at m
  obtain ⟨u,w⟩ := sep s m
  refine ⟨by rw [p.adj,u];decide,?_⟩
  intro y h
  obtain ⟨v,rfl⟩ := p.all y
  rw [p.atV] at h
  rw [p.adj,w v h];decide
end
end Relative.Packets.Duo.Case
