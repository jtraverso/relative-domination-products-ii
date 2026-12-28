import Relative.TwinBound
namespace Relative.Packets.Middle
open Finset Saturation ShapeTree Absorb
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096

def dual (k : Idx) (c : J → C) (a b z : I) :=
  (∀ i, c i = 3 ↔ i = none) ∧
  (∀ t, ∃ i, ∀ j, c j = t → contact k i j = true) ∧
  (∀ i, (c i = 0 ∨ c i = 1) → ∀ j, c j = c i → contact k i j = true) ∧
  a ≠ b ∧ c (some a) = 2 ∧ c (some b) = 2 ∧ c (some z) = 2 ∧
  (∀ j, contact k (some z) j = true ↔ c j = 2) ∧
  (∀ s ∈ allI.sublists, s.length ≤ 2 → (price k c s).length ≤ s.length ∨
    (s.length = 2 ∧ (∃ i ∈ s, c (some i) = 2) ∧ a ∉ s ∧ b ∉ s ∧
      (∃ i ∈ s, c (some i) = 0 ∨ c (some i) = 1) ∧
      ∃ y, (y = a ∨ y = b) ∧ (∀ i ∈ s, contact k (some i) (some y) = false) ∧
        ∀ j, (c j = 0 ∨ c j = 1) → ∀ i ∈ s, c (some i) = c j → contact k j (some y) = false))

instance (k : Idx) (c : J → C) (a b z : I) : Decidable (dual k c a b z) := by
  unfold dual
  infer_instance

namespace Position
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X} {k : Idx} (p : Position F x k)

theorem dualCost (c : J → C) {a b z : I} (q : dual k c a b z)
    (S : Finset X) (sm : S.card ≤ 2) (miss : x ∉ S) :
    (S.image (p.color c) ∪ colors (p.color c) (S.image F.1)).card ≤ S.card ∨
      twinPair F (p.color c) (p.v (some a)) (p.v (some b)) S := by
  let s := allI.filter fun i => decide ((p.e i).val ∈ S)
  have mem (i) : i ∈ s ↔ p.v (some i) ∈ S := by
    change i ∈ s ↔ (p.e i).val ∈ S
    simp [s,lists.1 i]
  have row (y) (r : y ∈ S) : ∃ i ∈ s, p.v (some i) = y := by
    have d : y ≠ x := by rintro rfl;exact miss r
    obtain ⟨i,rfl⟩ := allRows p.e y (mem_erase.mpr ⟨d,mem_univ _⟩)
    exact ⟨i,(mem i).mpr r,rfl⟩
  have bound : s.length ≤ S.card := by
    have eq : (s.toFinset.image (fun i => (p.e i).val)).card = s.length :=
      (card_image_of_injective _ (fun _ _ g => p.e.injective (Subtype.ext g))).trans
        (List.toFinset_card_of_nodup (List.Nodup.filter _ lists.2.1))
    exact eq.symm.le.trans (card_le_card (by
      intro y b
      obtain ⟨i,t,rfl⟩ := mem_image.mp b
      exact (mem i).mp (List.mem_toFinset.mp t)))
  rcases q.2.2.2.2.2.2.2.2 s (List.mem_sublists.mpr List.filter_sublist) (bound.trans sm) with
    f|⟨l,⟨i,r,h⟩,na,nb,⟨j,t,u⟩,y,d,g,v⟩
  swap
  · right
    refine ⟨by omega,mem_image.mpr ⟨_,(mem i).mp r,(p.atV _ _).trans h⟩,
      fun w => na ((mem a).mpr w),fun w => nb ((mem b).mpr w),
      ⟨_,(mem j).mp t,by rw [low,p.atV];exact u⟩,p.v (some y),?_,?_,?_⟩
    · rcases d with rfl|rfl <;> simp
    · intro w e
      obtain ⟨j,l,rfl⟩ := row w e
      rw [p.adj,g j l];decide
    intro w low' hit
    obtain ⟨j,rfl⟩ := p.all w
    obtain ⟨r,sel,eq⟩ := mem_image.mp hit
    obtain ⟨i,l,rfl⟩ := row r sel
    rw [low,p.atV] at low'
    rw [p.atV,p.atV] at eq
    rw [p.adj,v j low' i l eq];decide
  left
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le _).trans (f.trans bound))
  intro i g
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨lists.2.2 i,decide_eq_true ?_⟩
  rcases mem_union.mp g with t|t
  · obtain ⟨y,r,rfl⟩ := mem_image.mp t
    obtain ⟨i,u,rfl⟩ := row y r
    exact .inl ⟨i,u,(p.atV c _).symm⟩
  right
  intro j v
  obtain ⟨w,r,d⟩ := (mem_filter.mp t).2 _ ((p.atV c j).trans v)
  obtain ⟨y,m,rfl⟩ := mem_image.mp r
  obtain ⟨i,u,rfl⟩ := row y m
  exact ⟨i,u,(p.adj _ _).mp d⟩

theorem twinBound (c : J → C) (a b z : I) (q : dual k c a b z)
    (A : p.blue a) (B : p.blue b) : (sys F p.h.1).Bound 4 := by
  have cost := p.dualCost c q
  obtain ⟨cx,sup,safe',ne,ca,cb,cz,full,_⟩ := q
  have hit : Full (p.color c) 2 (F.1 (p.v (some z))) :=
    p.fillClass c _ _ fun j => (full j).mpr
  have az := (p.atV c _).trans ca
  have bz := (p.atV c _).trans cb
  refine Twin.bound (F:=F) (x:=x)
    ⟨p.h.1,p.iso,p.color c,?_,?_,?_,p.v (some a),p.v (some b),?_,?_,?_,
      p.v (some z),⟨(p.atV c _).trans cz,?_⟩,cost,?_⟩
  · intro i
    constructor
    · obtain ⟨j,rfl⟩ := p.all i
      rw [p.atV,cx]
      rintro rfl;rfl
    rintro rfl
    exact (p.atX c).trans ((cx none).mpr rfl)
  · intro t
    obtain ⟨i,h⟩ := sup t
    exact ⟨_,p.h.1.2.2.1 _,p.fillClass c t i h⟩
  · intro i l
    obtain ⟨j,rfl⟩ := p.all i
    rw [low,p.atV] at l
    right
    rw [p.atV]
    exact p.fillClass c _ _ (safe' _ l)
  · exact fun h => ne (p.e.injective (Subtype.ext h))
  · rintro _ (rfl|rfl)
    · exact az
    exact bz
  · intro s l h
    exact ⟨fun t => disjoint_left.mp (avoids p.h l h) t A,
      fun t => disjoint_left.mp (avoids p.h l h) t B⟩
  · apply (p.innerRow c _).mpr
    intro j d
    exact ((full j).mp d).trans cz.symm
  intro S t r
  obtain ⟨y,u,n,_⟩ := t.2.2.2.2.2
  apply n _ r
  apply hit
  rcases u with rfl|rfl
  · exact az
  exact bz

end
end Position
end Relative.Packets.Middle
