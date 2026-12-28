import Relative.BlockFrame
namespace Relative.OneBlock
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {c : X → Color} {d r : Local X}

def Tip (F : Frame X) (c : X → Color) (y : X) := c y = 0 ∧ ¬ Full c 0 (F.1 y)

def Narrow (F : Frame X) (c : X → Color) :=
  ∃ z, c z = 0 ∧ Full c 0 (F.1 z) ∧ (∀ i, c i ≠ 0 → z ∉ F.1 i) ∧
    (∀ s ∈ F.2, Full c 3 s → z ∉ s) ∧
    ∀ i, c i ≠ 0 → c i ≠ 3 → ∀ y, c y = 3 → y ∉ F.1 i

/-- The two remaining foreign colors cannot both be covered by
this tip together with one real row of color k and one more trace. -/
def Safe (F : Frame X) (c : X → Color) (y : X) (k : Color) :=
  ∀ i, c i = k → ∀ s ∈ F.2, ∃ z, c z ≠ 0 ∧ c z ≠ k ∧ z ∉ F.1 y ∧ z ∉ F.1 i ∧ z ∉ s

def SafeExt (F : Frame X) (c : X → Color) (y : X) (k : Color) :=
  ∀ s ∈ F.2, ∃ z, c z ≠ 0 ∧ c z ≠ k ∧ z ∉ F.1 y ∧ z ∉ s

structure Rule (F : Frame X) (c : X → Color) : Prop extends Basis F c where
  core : ∃ i, c i = 0 ∧ Full c 0 (F.1 i)
  onto : ∀ k, ∃ i, c i = k
  one : ∀ y, Tip F c y → ∀ k, k ≠ 0 → ¬ Full c k (F.1 y)
  rainbow : ∀ y, Tip F c y → ∀ k, k ≠ 0 → ∀ i j, c i ≠ 0 → c j ≠ 0 →
    c i ≠ c j → c i ≠ k → c j ≠ k →
    (∀ z, c z = k → z ∈ F.1 y ∨ z ∈ F.1 i ∨ z ∈ F.1 j) →
    Narrow F c ∧ k ≠ 3
  short : ∀ y, Tip F c y → ∀ i, c i = 3 → ∀ k, k ≠ 0 → k ≠ 3 →
    ∃ z, c z = k ∧ z ∉ F.1 y ∧ z ∉ F.1 i
  guardReal : ∀ i, c i ≠ 0 → ∃ y, c y = 0 ∧ y ∉ F.1 i ∧
    (Tip F c y → Safe F c y (c i))
  guardExt : ∀ k, k ≠ 0 → ∀ s ∈ F.2, Full c k s →
    ∃ y, c y = 0 ∧ y ∉ s ∧ (Tip F c y → SafeExt F c y k)

theorem nonzero (t : Tight F c d) : d.p ⊆ univ.erase 0 :=
  fun _ b => mem_erase.mpr ⟨fun e => t.no (e ▸ b),mem_univ _⟩

theorem bound3 (t : Tight F c d) : d.p.card ≤ 3 :=
  (card_le_card (nonzero t)).trans (by decide)

theorem overlap (a b : Finset Color) (x : 0 ∉ a) (y : 0 ∉ b) (s : Disjoint a b) :
    a.card + b.card ≤ 3 := by
  rw [← card_union_of_disjoint s]
  have l : a ∪ b ⊆ univ.erase 0 := by
    intro i m
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_union.mp m).elim x y
  exact (card_le_card l).trans (by decide)

theorem tip (t : Tight F c d) {y} (m : y ∈ d.a) (a : c y = 0) : Tip F c y := by
  obtain ⟨z,g,n⟩ := t.hole
  exact ⟨a,fun l => n (real m (l z g))⟩

theorem hit {y} (p : sees F d y) :
    (∃ i ∈ d.a, y ∈ F.1 i) ∨ ∃ s ∈ d.b, s ∈ F.2 ∧ y ∈ s := by
  obtain ⟨s,q,w⟩ := p
  rcases mem_union.mp q with a|a
  · obtain ⟨i,u,rfl⟩ := mem_image.mp a
    exact .inl ⟨i,u,w⟩
  exact .inr ⟨s,(mem_filter.mp a).1,(mem_filter.mp a).2,w⟩

theorem row {y} (p : sees F d y) (n : d.b = ∅) :
    ∃ i ∈ d.a, y ∈ F.1 i := (hit p).resolve_right (by simp [n])

theorem looseSize (t : Tight F c d) (a : 0 ∈ occ c d) :
    (loose c d).card + (occ c d).card = d.p.card + 1 := by
  have e : d.p ∩ occ c d = (occ c d).erase 0 := by
    ext k;rw [mem_inter,mem_erase]
    constructor
    · exact fun m => ⟨fun g => t.no (g ▸ m.1),m.2⟩
    rintro ⟨n,l⟩
    refine ⟨?_,l⟩
    obtain ⟨i,b,rfl⟩ := mem_image.mp l
    exact t.sel _ b n
  have q := card_sdiff_add_card_inter d.p (occ c d)
  rw [e] at q
  unfold loose
  have l := card_erase_add_one a
  omega

theorem atLeastTwo (g : Rule F c) (t : Tight F c d) (a : 0 ∈ occ c d) :
    2 ≤ d.p.card := by
  obtain ⟨y,m,u⟩ := mem_image.mp a
  have v := card_pos.mpr (show d.a.Nonempty from ⟨y,m⟩)
  have q := t.size
  by_contra! f
  have l := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [card_singleton];omega)).symm
  obtain ⟨k,w⟩ := card_pos.mp (show 0 < d.p.card by omega)
  apply g.one y (tip t m u) k (fun e => t.no (e ▸ w))
  intro z e
  obtain ⟨i,b,r⟩ := row (t.done k w z e) (card_eq_zero.mp (by omega))
  rw [l,mem_singleton] at b
  exact b ▸ r
end
end Relative.OneBlock
