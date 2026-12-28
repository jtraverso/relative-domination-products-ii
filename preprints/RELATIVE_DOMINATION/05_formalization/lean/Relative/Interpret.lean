import Relative.ShapeTree
namespace Relative.ShapeTree
open Finset Three Saturation
open scoped Classical
noncomputable section
variable {n : ℕ} {X : Type} [Fintype X] {F : Frame X} {x : X}

theorem alternative (h : Saturated F) {S : Finset X} (sub : S ⊆ T F x)
    (absent : S ∉ F.2) : ∃ a ∈ F.2, ∀ z ∈ T F x, z ∉ S → z ∈ a := by
  obtain ⟨W,u,b,g⟩ := missing h S absent
  have miss : x ∉ S := fun t => (mem_filter.mp (sub t)).2.1 rfl
  obtain ⟨s,p,d⟩ := g x miss
  have l := card_erase_add_one p
  have le : (W.erase s).card ≤ 1 := by omega
  by_cases a : (W.erase s).Nonempty
  · obtain ⟨v,m⟩ := a
    refine ⟨v,u (mem_erase.mp m).2,?_⟩
    intro z t q
    obtain ⟨v',r,k⟩ := g z q
    have ne : v' ≠ s := fun e => disjoint_left.mp (avoids h (u p) d) (e ▸ k) t
    exact (card_le_one.mp le v' (mem_erase.mpr ⟨ne,r⟩) v m) ▸ k
  refine ⟨s,u p,?_⟩
  intro z _ q
  obtain ⟨v',r,k⟩ := g z q
  by_cases ne : v' = s
  · exact ne ▸ k
  exact (a ⟨_,mem_erase.mpr ⟨ne,r⟩⟩).elim

variable {U : Finset X} (e : Fin n ≃ U) (c : Labels n)
def label (z : X) : C := if t : z ∈ U then c (e.symm ⟨z,t⟩) else 0

omit [Fintype X] in
theorem labelAt (i) : label e c (e i).val = c i := by simp [label,(e i).property]

omit [Fintype X] in
theorem allRows (z) (t : z ∈ U) : ∃ i, (e i).val = z := ⟨e.symm ⟨z,t⟩,by simp⟩

def Has (F : Frame X) (k : C) := ∃ s ∈ F.2, ∀ i, c i = k → (e i).val ∈ s

structure Box (F : Frame X) (e : Fin n ≃ U) (L H : M n) : Prop where
  lower : ∀ i j, L i j = true → (e j).val ∈ F.1 (e i).val
  upper : ∀ i j, (e j).val ∈ F.1 (e i).val → H i j = true

variable {L H : M n} {e : Fin n ≃ U} {c : Labels n} (b : Box F e L H)

omit [Fintype X] in
include b in
theorem supply (h : Valid F) (pair : ∀ i j, ({(e i).val,(e j).val} : Finset X) ∈ F.2)
    {k} (m : Supply L c k) : Has e c F k := by
  rcases m with ⟨i,g⟩|⟨i,j,g⟩
  · exact ⟨_,h.2.2.1 _,fun y t => b.lower _ _ (g y t)⟩
  refine ⟨_,pair i j,?_⟩
  intro y t
  rcases g y t with rfl|rfl <;> simp

omit [Fintype X] in
theorem liftSupply (m : ∀ k, Has e c F k) :
    ∀ k, ∃ s ∈ F.2, ∀ y ∈ U, label e c y = k → y ∈ s := by
  intro k
  obtain ⟨s,d,r⟩ := m k
  refine ⟨s,d,?_⟩
  intro y t
  obtain ⟨i,rfl⟩ := allRows e y t
  rw [labelAt];exact r i

include b
omit [Fintype X] in
theorem pattern (m : ∀ k, Has e c F k) (s : Shape L H c) :
    Pattern F U (label e c) := by
  refine ⟨liftSupply m,?_,?_,?_⟩
  · intro y t k
    obtain ⟨i,rfl⟩ := allRows e y t
    rw [labelAt]
    intro ne
    obtain ⟨j,g,d⟩ := s.1 i k ne
    exact ⟨_,(e j).property,(labelAt e c j).trans g,fun r => Bool.false_ne_true
      (d.symm.trans (b.upper i j r))⟩
  · intro y t z w
    obtain ⟨i,rfl⟩ := allRows e y t
    obtain ⟨j,rfl⟩ := allRows e z w
    rw [labelAt,labelAt]
    intro d
    obtain ⟨a,q,r,l,u⟩ := s.2.1 i j d
    refine ⟨_,(e a).property,by rwa [labelAt],by rwa [labelAt],?_,?_⟩
    · exact fun f => Bool.false_ne_true (l.symm.trans (b.upper i a f))
    exact fun f => Bool.false_ne_true (u.symm.trans (b.upper j a f))
  intro k
  obtain ⟨i,t,o⟩ := s.2.2 k
  refine ⟨_,(e i).property,(labelAt e c i).trans t,?_⟩
  rcases o with a|a
  · left;intro y d
    obtain ⟨j,rfl⟩ := allRows e y d
    rw [labelAt];exact fun r => b.lower _ _ (a j r)
  right;intro y d
  obtain ⟨j,rfl⟩ := allRows e y d
  rw [labelAt];exact fun r => a j (b.upper _ _ r)

omit [Fintype X] in
theorem centered (m : ∀ k, Has e c F k) (s : Center L H c) :
    Focus.Rule F U (label e c) := by
  refine ⟨liftSupply m,?_,?_,?_⟩
  · obtain ⟨z,r,t⟩ := s.2.1
    refine ⟨_,(e z).property,(labelAt e c z).trans r,?_⟩
    intro y d
    obtain ⟨i,rfl⟩ := allRows e y d
    rw [labelAt]
    exact ⟨fun g => (t i).2 (b.upper _ _ g),fun g => b.lower _ _ ((t i).1 g)⟩
  · intro y d q a u
    obtain ⟨i,rfl⟩ := allRows e y d
    obtain ⟨j,rfl⟩ := allRows e a u
    rw [labelAt] at q
    rw [labelAt,labelAt]
    exact fun g => b.lower _ _ (s.2.2.1 _ q _ g)
  intro y d
  obtain ⟨i,rfl⟩ := allRows e y d
  rw [labelAt]
  intro q k ne
  obtain ⟨z,r,t⟩ := s.2.2.2 i q k ne
  exact ⟨_,(e z).property,(labelAt e c z).trans r,
    fun f => Bool.false_ne_true (t.symm.trans (b.upper i z f))⟩
end
end Relative.ShapeTree
