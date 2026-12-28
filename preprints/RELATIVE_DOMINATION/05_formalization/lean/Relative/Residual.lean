import Relative.FrameGraph
import Relative.Shared

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X}

theorem order : Fintype.card (Vertex (Fin 9)) = 521 := by
  simp [Vertex, Fintype.card_finset]

def Exact (L : Finset (Finset X)) (n : ℕ) (R : X → Prop) :=
  Rank L n R ∧ ∃ S ⊆ L, S.card = n ∧ Covers S R

omit [Fintype X] in
theorem two (h : Saturated F) {s : Finset X} (m : s ∉ F.2)
    (r : Rank F.2 2 (fun x => x ∉ s)) : Exact F.2 2 (fun x => x ∉ s) := by
  obtain ⟨a,b,d,c⟩ := missing h s m
  exact ⟨r,a,b,le_antisymm d (r a b c),c⟩

omit [Fintype X] in
theorem pairs (h : Valid F) {a b : Finset X} (m : a ∈ F.2) (n : b ∈ F.2) :
    Rank F.2 2 (fun x => x ∉ a ∪ b) := by
  intro S s c
  have d := h.2.2.2 (insert a (insert b S)) (insert_subset m (insert_subset n s)) (by
    intro x _
    by_cases t : x ∈ a
    · exact ⟨_,mem_insert_self ..,t⟩
    by_cases u : x ∈ b
    · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),u⟩
    obtain ⟨z,p,q⟩ := c x (by simp [t,u])
    exact ⟨_,mem_insert_of_mem (mem_insert_of_mem p),q⟩)
  have f := d.trans ((card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1))
  omega

omit [Fintype X] in
theorem singles (h : Saturated F) (x : X) : ({x} : Finset X) ∈ F.2 :=
  down h (h.1.2.2.1 x) (singleton_subset_iff.mpr (h.1.1 x))

theorem twoIsolated (h : Saturated F) (size : (isolated F).card = 2) :
    Exact F.2 2 (fun z => z ∉ isolated F) := by
  apply two h
  · intro m
    have a := separate h _ m
    rw [inter_self,size] at a
    contradiction
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp size
  rw [e]
  simpa using pairs h.1 (singles h y) (singles h x)

theorem coreTail (h : Saturated F) {x : X} (m : x ∈ isolated F) {y : X} (ne : y ≠ x) :
    Exact F.2 2 (fun z => z ∉ insert x (F.1 y)) := by
  apply two h
  · intro a
    have b : insert y (F.1 x) ∈ F.2 := by
      apply down h a
      rw [iso x m]
      exact insert_subset (mem_insert_of_mem (h.1.1 y)) (singleton_subset_iff.mpr (mem_insert_self ..))
    have e := edge h x y b a
    rw [iso x m] at e
    exact ne (mem_singleton.mp e)
  simpa using pairs h.1 (singles h x) (h.1.2.2.1 y)

theorem core (h : Saturated F) {x : X} (m : x ∈ isolated F) {y : X} (ne : y ≠ x) :
    Exact F.2 3 (fun z => z ≠ x) := by
  have r : Rank F.2 3 (fun z => z ≠ x) := by
    simpa using (memberIff h _).mp (singles h x)
  obtain ⟨S,s,e,t⟩ := (coreTail h m ne).2
  have c : Covers (insert (F.1 y) S) (fun z => z ≠ x) := by
    intro z n
    by_cases a : z ∈ F.1 y
    · exact ⟨_,mem_insert_self ..,a⟩
    obtain ⟨u,d,b⟩ := t z (by simp [n,a])
    exact ⟨_,mem_insert_of_mem d,b⟩
  have sub := insert_subset (h.1.2.2.1 y) s
  exact ⟨r,_,sub,le_antisymm ((card_insert_le ..).trans (by omega)) (r _ sub c),c⟩

def K (F : Frame X) (x : X) := univ.filter (fun y => y ≠ x ∧ ({x,y} : Finset X) ∈ F.2)
def T (F : Frame X) (x : X) := univ.filter (fun y => y ≠ x ∧ y ∉ K F x)

theorem critical (h : Saturated F) {x y : X} (n : y ≠ x) :
    y ∈ K F x ↔ Rank F.2 3 (fun z => z ≠ x ∧ z ≠ y) := by
  simp [K,n,memberIff h]

theorem tail (h : Saturated F) {x y : X} (n : y ∈ T F x) :
    Exact F.2 2 (fun z => z ≠ x ∧ z ≠ y) := by
  obtain ⟨_,a,b⟩ := mem_filter.mp n
  have z : ({x,y} : Finset X) ∉ F.2 := fun t => b (mem_filter.mpr ⟨mem_univ _,a,t⟩)
  simpa using two h z (by simpa using pairs h.1 (singles h y) (singles h x))

theorem avoids (h : Saturated F) {x : X} {s} (m : s ∈ F.2) (t : x ∈ s) :
    Disjoint s (T F x) := by
  refine disjoint_left.mpr fun y a b => ?_
  obtain ⟨_,n,r⟩ := mem_filter.mp b
  exact r (mem_filter.mpr ⟨mem_univ _,n,down h m (insert_subset t (singleton_subset_iff.mpr a))⟩)
