import Relative.MidLift
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation Absorb

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096

def interior (k : Idx) (c : J → C) (i : J) :=
  ∀ j, contact k i j = true → c j = c i

instance (k : Idx) (c : J → C) (i : J) : Decidable (interior k c i) := by
  unfold interior
  infer_instance

def wide (k : Idx) (c : J → C) (lite : Bool := false) : Prop :=
  c none = 3 ∧
  (∀ i, (c i = 0 ∨ c i = 1) → ∀ j, c j = 3 → (lite = true → j = none) → contact k i j = false) ∧
  (∀ t, t ≠ 3 →
    (∃ i, c i = t ∧ interior k c i) ∨
    (∀ i, c i = t → ∀ j, c j = t → contact k i j = true)) ∧
  (∀ s ∈ allI.sublists, s.length ≤ 2 →
    (price k c s).length ≤ s.length ∨
    (s.length = 2 ∧ (∃ i ∈ s, c (some i) = 2 ∨ c (some i) = 3) ∧
      (∀ i ∈ s, (lite = false → c (some i) ≠ 3) ∧ (c (some i) = 2 → ¬ interior k c (some i))) ∧
      ∃ j, c j = 2 ∧ ∀ i ∈ s, contact k (some i) j = false))

instance (k : Idx) (c : J → C) (lite : Bool) : Decidable (wide k c lite) := by
  unfold wide
  infer_instance

def zone (k : Idx) (c : J → C) :=
  wide k c ∧
  (∀ t, t ≠ 2 → t ≠ 3 → ∃ i, ∀ j, c j = t → contact k i j = true)

instance (k : Idx) (c : J → C) : Decidable (zone k c) := by
  unfold zone
  infer_instance

def directZone (k : Idx) (c : J → C) :=
  zone k c ∧
  (∃ i, ∀ j, c j = 2 → contact k i j = true) ∧
  (∃ i j, ∀ y, (c y = 2 ∧ interior k c y) ∨ c y = 3 ∨
    contact k i y = true ∨ contact k j y = true)

instance (k : Idx) (c : J → C) : Decidable (directZone k c) := by
  unfold directZone
  infer_instance

namespace Position
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}
variable {k : Idx} (p : Position F x k) (c : J → C)

theorem innerRow (i : J) : inside F (p.color c) (p.v i) ↔ interior k c i := by
  constructor
  · intro h j b
    have f := h _ ((p.adj _ _).mpr b)
    rw [p.atV,p.atV] at f
    exact f
  intro h y b
  obtain ⟨j,rfl⟩ := p.all y
  rw [p.atV,p.atV]
  exact h j ((p.adj _ _).mp b)

def protect (y : X) (t : C) := inside F (p.color c) y ∨ Full (p.color c) t (F.1 y)

def watch (lite : Bool) (y : X) := p.color c y = 3 ∧ (lite = true → y = x)

theorem zonePure {lite : Bool} (q : wide k c lite) (S : Finset X) (sm : S.card ≤ 2) (miss : x ∉ S)
    (good : ¬ exposed F (p.color c) (p.protect c) (p.watch c lite) S) :
    (S.image (p.color c) ∪ colors (p.color c) (S.image F.1)).card ≤ S.card := by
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
  have f : (price k c s).length ≤ s.length := by
    rcases q.2.2.2 s (List.mem_sublists.mpr List.filter_sublist) (bound.trans sm) with
      l|⟨l,⟨i,r,t⟩,d,⟨j,h,u⟩⟩
    · exact l
    have n (y) (m : y ∈ S) : p.v j ∉ F.1 y := by
      obtain ⟨w,e,rfl⟩ := row y m
      rw [p.adj,u w e];decide
    exact (good ⟨by omega,⟨_,(mem i).mp r,by rw [p.atV];exact t⟩,
      fun y m => ⟨by
        obtain ⟨w,e,rfl⟩ := row y m
        rintro ⟨eq,loc⟩
        rw [p.atV] at eq
        cases lite with
        | false => exact (d w e).1 rfl eq
        | true => exact miss (loc rfl ▸ m),by
        intro f g
        rcases g with a|a
        · obtain ⟨w,e,rfl⟩ := row y m
          rw [p.atV] at f
          exact (d w e).2 f ((p.innerRow c _).mp a)
        exact n y m (a _ ((p.atV c j).trans h))⟩,
      ⟨_,(p.atV c j).trans h,n⟩⟩).elim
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

theorem fillClass (t r) (w : ∀ y, c y = t → contact k r y = true) :
    Full (p.color c) t (F.1 (p.v r)) := by
  intro y m
  obtain ⟨u,rfl⟩ := p.all y
  rw [p.atV] at m
  exact (p.adj _ _).mpr (w u m)

theorem watchedBound {lite : Bool} (q : wide k c lite)
    (supply : ∀ t, ∃ s ∈ F.2, Full (p.color c) t s)
    (ban : ∀ s ∈ F.2, (∀ y, p.color c y = 2 ∧ inside F (p.color c) y → y ∈ s) →
      ¬ ∀ y, p.watch c lite y → y ∈ s) : (sys F p.h.1).Bound 4 := by
  have hi := (p.atX c).trans q.1
  refine ReserveKit.bound (F:=F) (x:=x)
    ⟨p.h.1,p.iso,p.color c,.inr hi,supply,p.protect c,fun _ h => h,
      ?_,?_,p.watch c lite,fun _ f => f.1,fun e => False.elim ((by decide : (3 : C) ≠ 2) (hi.symm.trans e)),p.zonePure c q,fun y => p.color c y = 2 ∧ inside F (p.color c) y,?_,ban,?_⟩
  · intro t d
    rw [hi] at d
    rcases q.2.2.1 t d with ⟨i,l,b⟩|b
    · have f := (p.innerRow c i).mpr b
      exact .inl ⟨_,(p.atV c _).trans l,f,.inl f⟩
    right
    intro y m
    obtain ⟨j,rfl⟩ := p.all y
    rw [p.atV] at m
    exact .inr (p.fillClass c t j (b j m))
  · intro e
    rw [hi] at e
    contradiction
  · intro y h
    exact ⟨h.1,.inr ⟨.inl h.2,by rw [hi,h.1];decide⟩⟩
  intro i d
  have not2 : p.color c i ≠ 2 := by rcases d with h|h <;> rw [h] <;> decide
  constructor
  · intro y h b
    exact not2 ((h.2 _ (p.h.1.2.1 _ _ b)).trans h.1)
  intro y h b
  obtain ⟨s,rfl⟩ := p.all i
  obtain ⟨t,rfl⟩ := p.all y
  unfold low at d
  obtain ⟨eq,loc⟩ := h
  rw [p.atV] at d eq
  have atNone (f : lite = true) : t = none := by
    cases t with
    | none => rfl
    | some j => exact ((mem_erase.mp (p.e j).property).1 (loc f)).elim
  exact Bool.noConfusion ((q.2.1 s d t eq atNone).symm.trans ((p.adj _ _).mp b))

theorem wideBound (q : wide k c)
    (supply : ∀ t, ∃ s ∈ F.2, Full (p.color c) t s)
    (ban : ∀ s ∈ F.2, (∀ y, p.color c y = 2 ∧ inside F (p.color c) y → y ∈ s) →
      ¬ Full (p.color c) 3 s) : (sys F p.h.1).Bound 4 :=
  p.watchedBound c q supply fun s l h f => ban s l h fun y e => f y ⟨e,by simp⟩

theorem zoneBound (q : zone k c)
    (third : ∃ s ∈ F.2, Full (p.color c) 3 s)
    (sup : ∃ s ∈ F.2, Full (p.color c) 2 s)
    (ban : ∀ s ∈ F.2, (∀ y, p.color c y = 2 ∧ inside F (p.color c) y → y ∈ s) →
      ¬ Full (p.color c) 3 s) : (sys F p.h.1).Bound 4 := by
  refine p.wideBound c q.1 ?_ ban
  · intro t
    by_cases h : t = 2
    · subst t;exact sup
    by_cases u : t = 3
    · subst t;exact third
    obtain ⟨r,w⟩ := q.2 t h u
    exact ⟨_,p.h.1.2.2.1 _,p.fillClass c t r w⟩

theorem directBase (q : directZone k c)
    (third : ∃ s ∈ F.2, Full (p.color c) 3 s) : (sys F p.h.1).Bound 4 := by
  obtain ⟨u,⟨r,w⟩,i,j,cov⟩ := q
  have l := p.h.1.2.2.1
  apply p.zoneBound c u third ⟨_,l _,p.fillClass c 2 r w⟩
  intro s a b f
  have h := p.h.1.2.2.2 {s,F.1 (p.v i),F.1 (p.v j)}
    (insert_subset a (insert_subset (l _) (singleton_subset_iff.mpr (l _)))) (by
      intro y _
      obtain ⟨v,rfl⟩ := p.all y
      rcases cov v with d|d|d|d
      · exact ⟨_,mem_insert_self ..,b _ ⟨(p.atV c _).trans d.1,(p.innerRow c v).mpr d.2⟩⟩
      · exact ⟨_,mem_insert_self ..,f _ ((p.atV c _).trans d)⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),(p.adj _ _).mpr d⟩
      exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),(p.adj _ _).mpr d⟩)
  exact absurd (h.trans card_le_three) (by decide)

theorem lastOnly (h : ∀ j, c j = 3 → j = none) :
    ∃ s ∈ F.2, Full (p.color c) 3 s := by
  refine ⟨_,p.h.1.2.2.1 _,p.fillClass c 3 none ?_⟩
  intro j d
  rw [h j d];rfl

theorem directBound (q : directZone k c) (h : ∀ j, c j = 3 → j = none) :
    (sys F p.h.1).Bound 4 := p.directBase c q (p.lastOnly c h)

theorem jointBound (q : directZone k c) (i : I) (r : p.key i)
    (h : ∀ j, c j = 3 → j = none ∨ j = some i) : (sys F p.h.1).Bound 4 := by
  apply p.directBase c q
  refine ⟨_,(mem_filter.mp r).2.2,?_⟩
  intro y d
  obtain ⟨j,rfl⟩ := p.all y
  rw [p.atV] at d
  rcases h j d with rfl|rfl
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_singleton_self _)

theorem extendedBound (q : zone k c) (only : ∀ j, c j = 3 → j = none) (i j : I) (a : p.add i j)
    (cov : ∀ t, c t = 2 → t = some j ∨ contact k (some i) t = true)
    (z : I) (b : p.blue z) (inn : c (some z) = 2 ∧ interior k c (some z)) :
    (sys F p.h.1).Bound 4 := by
  apply p.zoneBound c q (p.lastOnly c only)
  · refine ⟨_,a,?_⟩
    intro y h
    obtain ⟨v,rfl⟩ := p.all y
    rw [p.atV] at h
    rcases cov v h with rfl|d
    · exact mem_insert_self ..
    exact mem_insert_of_mem ((p.adj _ _).mpr d)
  intro s h l f
  have u := l _ ⟨(p.atV c _).trans inn.1,(p.innerRow c _).mpr inn.2⟩
  exact disjoint_left.mp (avoids p.h h (f x ((p.atX c).trans q.1.1))) u b

end
end Position
end Relative.Packets.Middle
