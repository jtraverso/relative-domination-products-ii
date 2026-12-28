import Relative.OneBlock

namespace Relative.OneBlock
open Finset Saturation Absorb
open scoped Classical
noncomputable section
abbrev Color := Fin 4
variable {X : Type} {F : Frame X} {c : X → Color}

structure Basis (F : Frame X) (c : X → Color) : Prop where
  supply : ∀ k, ∃ s ∈ F.2, Full c k s
  other : ∀ i, c i ≠ 0 → Full c (c i) (F.1 i)

structure Local (X : Type) where
  a : Finset X
  b : Finset (Finset X)
  p : Finset Color

def pool (F : Frame X) (r : Local X) := r.a.image F.1 ∪ r.b.filter (· ∈ F.2)
def sees (F : Frame X) (r : Local X) (x : X) := ∃ s ∈ pool F r, x ∈ s
def occ (c : X → Color) (r : Local X) := r.a.image c
def loose (c : X → Color) (r : Local X) := r.p \ occ c r

structure Tight (F : Frame X) (c : X → Color) (r : Local X) : Prop where
  no : 0 ∉ r.p
  hole : ∃ y, c y = 0 ∧ ¬ sees F r y
  size : r.a.card + r.b.card = r.p.card
  sel : ∀ i ∈ r.a, c i ≠ 0 → c i ∈ r.p
  done : ∀ k ∈ r.p, ∀ y, c y = k → sees F r y

def Runs (c : X → Color) (r d : Local X) :=
  Disjoint (loose c r) (occ c d)

def Threat (F : Frame X) (c : X → Color) (r d : Local X) :=
  Tight F c d ∧ Runs c r d ∧ Disjoint (loose c d) r.p

structure Test (F : Frame X) (c : X → Color) : Prop extends Basis F c where
  pair : ∀ d r, Tight F c d → Tight F c r → 0 ∈ occ c d → 0 ∈ occ c r →
    Runs c d r → Runs c r d → ∃ k ∈ loose c d, k ∈ r.p
  watch : ∀ r, Tight F c r → 0 ∉ occ c r →
    ∃ y, c y = 0 ∧ ¬ sees F r y ∧ ∀ d, Threat F c r d → y ∉ d.a

theorem member (h : Valid F) (r : Local X) : pool F r ⊆ F.2 := by
  intro s a
  rcases mem_union.mp a with d|d
  · obtain ⟨i,_,rfl⟩ := mem_image.mp d
    exact h.2.2.1 _
  exact (mem_filter.mp d).2

theorem cost (F : Frame X) (r : Local X) : (pool F r).card ≤ r.a.card + r.b.card :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))

theorem real {r : Local X} {i y : X} (a : i ∈ r.a) (t : y ∈ F.1 i) : sees F r y :=
  ⟨_,mem_union_left _ (mem_image_of_mem _ a),t⟩

theorem bound (h : Valid F) (g : Test F c) : (sys F h).Bound 4 := by
  intro D cov
  letI := D.fin
  let O (v) := (D.A v).image c
  let need (v) (k) := ∀ u, D.J.Adj v u → k ∉ O u
  let L (v) := univ.filter fun k => k ≠ 0 ∧ (k ∈ O v ∨ (v ∈ D.R ∧ need v k))
  let R (v) : Local X := ⟨D.A v,D.B v,L v⟩
  let P (v) := if (L v).card < w D v then insert 0 (L v) else L v
  have missing v (a : v ∈ D.R) y (n : ¬ sees F (R v) y) :
      ∃ u, D.J.Adj v u ∧ y ∈ D.A u := by
    rcases cov v a y with ⟨i,t,b⟩|⟨s,t,b,m⟩|b
    · exact (n (real t b)).elim
    · exact (n ⟨s,mem_union_right _ (mem_filter.mpr ⟨t,b⟩),m⟩).elim
    exact b
  have complete v k (t : k ∈ L v) : Serves (pool F (R v)) k c := by
    intro y e
    obtain ⟨n,p⟩ := (mem_filter.mp t).2
    rcases p with o|⟨a,q⟩
    · obtain ⟨i,u,rfl⟩ := mem_image.mp o
      exact real u (g.other _ n _ e)
    by_contra d
    obtain ⟨u,j,l⟩ := missing v a y d
    exact q u j (e ▸ mem_image_of_mem c l)
  choose s m f using g.supply
  have charge v (T : Finset Color) (t : ∀ k ∈ T, Serves (pool F (R v)) k c) :
      T.card ≤ w D v :=
    (budget (c := c) h.2.2.2 _ (member h (R v)) T t s m f).trans (cost F (R v))
  have sub v : L v ⊆ P v := by unfold P;split;exact subset_insert ..;exact Subset.refl _
  have keep v k (n : k ≠ 0) (t : k ∈ O v) : k ∈ L v :=
    mem_filter.mpr ⟨mem_univ _,n,.inl t⟩
  have tight v (n : 0 ∉ P v) : Tight F c (R v) := by
    have z : 0 ∉ L v := fun p => n (sub v p)
    have l : w D v ≤ (L v).card := Nat.le_of_not_lt fun p => n (by simp [P,p])
    refine ⟨z,?_,le_antisymm l (charge v _ (complete v)),?_,complete v⟩
    · by_contra! d
      have q := charge v (insert 0 (L v)) (by
        intro k w
        rcases mem_insert.mp w with rfl|b
        · exact d
        exact complete v k b)
      rw [card_insert_of_notMem z] at q
      omega
    exact fun i a b => keep v _ b (mem_image_of_mem _ a)
  have runs v u (e : D.J.Adj v u) : Runs c (R v) (R u) := by
    apply disjoint_left.mpr
    intro k a b
    obtain ⟨t,q⟩ := mem_sdiff.mp a
    exact ((mem_filter.mp t).2.2.resolve_left q).2 u e b
  have res : Fintype.card Color * gamma (closed D.J) D.R ≤ ∑ v, w D v := by
    apply recolor D.J D.R 0 P O
    · intro v;unfold P;split
      next l => exact (card_insert_le ..).trans l
      exact charge _ _ (complete v)
    · exact fun v k a b => sub v (keep v k a b)
    · intro v a k d
      by_cases l : k = 0
      · subst k
        obtain ⟨y,b,t⟩ := (tight v d).hole
        obtain ⟨u,e,j⟩ := missing v a y t
        exact ⟨u,e,b ▸ mem_image_of_mem _ j⟩
      by_contra! w
      exact d (sub _ (mem_filter.mpr ⟨mem_univ _,l,.inr ⟨a,w⟩⟩))
    · intro u l n v p q e
      obtain ⟨k,m,t⟩ := g.pair _ _ (tight u n) (tight v q) l p (runs u v e) (runs v u (D.J.symm e))
      exact ⟨k,sub _ (mem_sdiff.mp m).1,(mem_sdiff.mp m).2,sub _ t⟩
    intro v a n b
    obtain ⟨y,e,t,d⟩ := g.watch _ (tight v n) b
    obtain ⟨u,l,j⟩ := missing v a y t
    refine ⟨u,l,e ▸ mem_image_of_mem c j,?_⟩
    by_contra! z
    exact d _ ⟨tight u z.1,runs v u l,disjoint_left.mpr (by
      intro k p q
      exact z.2 k (sub _ (mem_sdiff.mp p).1) (mem_sdiff.mp p).2 (sub _ q))⟩ j
  unfold w at res
  rw [sum_add_distrib] at res
  exact res
end
end Relative.OneBlock
