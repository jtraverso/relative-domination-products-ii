import Relative.Absorb

namespace Relative.Shared
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X C : Type} [Fintype C] [DecidableEq C]

/-- Several incomplete blocks may use the same reserve. Only actual
incomplete rows and rows of the reserve need to protect each other. -/
structure Kit (F : Frame X) (c : X → C) where
  dest : C → C
  idem : ∀ k, dest (dest k) = dest k
  patch : X → Finset X
  mem : ∀ x, patch x ∈ F.2
  ext : ∀ x, F.1 x ⊆ patch x
  supply : C → Finset X
  inside : ∀ k, supply k ∈ F.2
  fills : ∀ k, Full c k (supply k)
  rep : ∀ k, dest k = k → ∃ y, c y = k
  spill : ∀ x, ¬ Full c (c x) (patch x) →
    dest (c x) ≠ c x ∧ Full c (dest (c x)) (patch x)
  guard : ∀ y x, (dest (c y) = c y ∨ ¬ Full c (c y) (patch y)) →
    ¬ Full c (c x) (patch x) → dest (c x) = dest (c y) → c x ≠ c y → x ∈ patch y

variable {F : Frame X} {c : X → C} (p : Kit F c) (D : Stock X (Finset X))

def pool (v : D.H) := (D.A v).image p.patch ∪ (D.B v).filter (· ∈ F.2)
def good (v : D.H) (k : C) := Serves (pool p D v) k c
def need (k : C) := D.R.filter fun v => ¬ ∃ u, closed D.J u v ∧ good p D u k
def gap (v : D.H) (x : X) := ¬ ∃ a ∈ pool p D v, x ∈ a
def risk (x : X) := ¬ Full c (c x) (p.patch x)
def Protect (y : X) := p.dest (c y) = c y ∨ risk p y

omit [Fintype C] [DecidableEq C] in
theorem filled (v : D.H) {y : X} (a : y ∈ D.A v) {k : C}
    (t : Full c k (p.patch y)) : good p D v k :=
  fun _ e => ⟨_,mem_union_left _ (mem_image_of_mem p.patch a),t _ e⟩

omit [Fintype C] [DecidableEq C] in
theorem findGap {v : D.H} {k : C} (m : ¬ good p D v k) :
    ∃ x, c x = k ∧ gap p D v x := by
  by_contra! n
  exact m fun x e => of_not_not (n x e)

omit [Fintype C] [DecidableEq C] in
theorem absent {v : D.H} {k : C} (m : v ∈ need p D k) : ¬ good p D v k :=
  fun t => (mem_filter.mp m).2 ⟨v,self _ _,t⟩

omit [Fintype C] [DecidableEq C] in
theorem safe {x : X} (t : p.dest (c x) = c x) : Full c (c x) (p.patch x) :=
  by_contra fun n => (p.spill x n).1 t

variable {valid : ∀ x, x ∈ F.1 x} (cover : D.Cover (model F valid))
include cover
omit [Fintype C] [DecidableEq C] in
theorem donor {v : D.H} (hv : v ∈ D.R) {x} (n : gap p D v x) :
    ∃ u, D.J.Adj u v ∧ x ∈ D.A u := by
  rcases cover v hv x with ⟨y,t,s⟩|⟨a,t,s⟩|⟨u,e,d⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem p.patch t),p.ext _ s⟩).elim
  · exact (n ⟨a,mem_union_right _ (mem_filter.mpr ⟨t,s.1⟩),s.2⟩).elim
  exact ⟨u,D.J.symm e,d⟩

omit [Fintype C] [DecidableEq C] in
theorem risky {v : D.H} {k} (m : v ∈ need p D k) {x} (eq : c x = k)
    (n : gap p D v x) : risk p x := by
  subst k
  obtain ⟨u,e,a⟩ := donor p D cover (mem_filter.mp m).1 n
  exact fun t => (mem_filter.mp m).2 ⟨u,.inr e,filled p D u a t⟩

omit [Fintype C] [DecidableEq C] in
theorem moves {v : D.H} {k} (m : v ∈ need p D k) : p.dest k ≠ k := by
  obtain ⟨x,rfl,n⟩ := findGap p D (absent p D m)
  exact (p.spill x (risky p D cover m rfl n)).1

omit [Fintype C] [DecidableEq C] in
theorem lock {v : D.H} {k} (m : v ∈ need p D k) {y} (a : y ∈ D.A v)
    (t : Protect p y) (e : p.dest k = p.dest (c y)) : k = c y := by
  by_contra b
  obtain ⟨x,rfl,n⟩ := findGap p D (absent p D m)
  exact n ⟨_,mem_union_left _ (mem_image_of_mem p.patch a),
    p.guard y x t (risky p D cover m rfl n) e b⟩

variable (I : C → Finset D.H) (sub : ∀ k, I k ⊆ need p D k)

def drop (v : D.H) := univ.filter fun j => ∃ k, v ∈ I k ∧ p.dest k = j
def Q (v : D.H) := univ.filter fun k => v ∈ I k ∨ (good p D v k ∧ k ∉ drop p D I v)

omit cover in
theorem fixed {v : D.H} {j} (a : j ∈ drop p D I v) : p.dest j = j := by
  obtain ⟨k,_,rfl⟩ := (mem_filter.mp a).2
  exact p.idem k

include sub
theorem paid (rank : Rank F.2 (Fintype.card C) (fun _ => True)) (v : D.H) :
    (Q p D I v).card ≤ w D v := by
  let f (j) := if t : p.dest j = j then p.patch (p.rep j t).choose else p.supply j
  let T := drop p D I v
  let S := pool p D v ∪ T.image f
  have dis : Disjoint (Q p D I v) T := by
    refine disjoint_left.mpr fun k a b => ?_
    rcases (mem_filter.mp a).2 with m|m
    · exact moves p D cover (sub _ m) (fixed p D I b)
    exact m.2 b
  have lib : S ⊆ F.2 := by
    intro a m
    rcases mem_union.mp m with h|h
    · rcases mem_union.mp h with b|b
      · obtain ⟨x,_,rfl⟩ := mem_image.mp b
        exact p.mem x
      exact (mem_filter.mp b).2
    obtain ⟨j,b,rfl⟩ := mem_image.mp h
    simp only [f,dif_pos (fixed p D I b)]
    exact p.mem _
  have done : ∀ k ∈ Q p D I v ∪ T, Serves S k c := by
    intro k m x e
    by_cases a : ∃ s ∈ pool p D v, x ∈ s
    · obtain ⟨s,t,u⟩ := a
      exact ⟨s,mem_union_left _ t,u⟩
    rcases mem_union.mp m with h|h
    · have b := ((mem_filter.mp h).2.resolve_right fun z => a (z.1 x e))
      have t : p.dest k ∈ T := mem_filter.mpr ⟨mem_univ _,k,b,rfl⟩
      refine ⟨_,mem_union_right _ (mem_image_of_mem f t),?_⟩
      simp only [f,dif_pos (p.idem k)]
      have cy := (p.rep _ (p.idem k)).choose_spec
      have r := risky p D cover (sub k b) e a
      apply p.guard _ x _ r
      · rw [cy,e,p.idem]
      · rw [cy,e]; exact (moves p D cover (sub k b)).symm
      · exact .inl (by rw [cy,p.idem])
    · refine ⟨_,mem_union_right _ (mem_image_of_mem f h),?_⟩
      have t := fixed p D I h
      simp only [f,dif_pos t]
      have cy := (p.rep _ t).choose_spec
      exact safe p (x := (p.rep k t).choose) (by rw [cy,t]) x (e.trans cy.symm)
  have b := budget rank S lib _ done p.supply p.inside p.fills
  rw [card_union_of_disjoint dis] at b
  have cost : (pool p D v).card ≤ w D v :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
  exact Nat.le_of_add_le_add_right (b.trans ((card_union_le ..).trans
    (Nat.add_le_add cost card_image_le)))

theorem projected (ind : ∀ k, ∀ u ∈ I k, ∀ v ∈ I k, ¬ D.J.Adj u v)
    (dom : ∀ k, Dominates (closed D.J) (I k) (need p D k))
    (j : C) (v : D.H) (hv : v ∈ D.R) :
    ∃ u, j ∈ Q p D I u ∧ closed D.J u v := by
  have keep {u} (a : good p D u j) (b : j ∉ drop p D I u) :
      j ∈ Q p D I u := mem_filter.mpr ⟨mem_univ _,.inr ⟨a,b⟩⟩
  by_cases t : p.dest j = j
  · by_cases g : good p D v j
    · by_cases d : j ∈ drop p D I v
      · obtain ⟨k,b,rfl⟩ := (mem_filter.mp d).2
        have m := sub k b
        obtain ⟨x,rfl,n⟩ := findGap p D (absent p D m)
        obtain ⟨u,e,a⟩ := donor p D cover hv n
        have r := risky p D cover m rfl n
        refine ⟨u,keep (filled p D u a (p.spill x r).2) ?_,.inr e⟩
        intro f
        obtain ⟨l,w',z⟩ := (mem_filter.mp f).2
        have eq := lock p D cover (sub l w') a (.inr r) z
        exact ind (c x) u (eq ▸ w') v b e
      exact ⟨v,keep g d,self _ _⟩
    obtain ⟨y,rfl,n⟩ := findGap p D g
    obtain ⟨u,e,a⟩ := donor p D cover hv n
    refine ⟨u,keep (filled p D u a (safe p t)) ?_,.inr e⟩
    intro d
    obtain ⟨k,b,z⟩ := (mem_filter.mp d).2
    exact moves p D cover (sub k b) (z.trans
      (lock p D cover (sub k b) a (.inl t) (z.trans t.symm)).symm)
  by_cases g : ∃ u, closed D.J u v ∧ good p D u j
  · obtain ⟨u,e,a⟩ := g
    exact ⟨u,keep a (fun d => t (fixed p D I d)),e⟩
  obtain ⟨u,m,e⟩ := dom j _ (mem_filter.mpr ⟨hv,g⟩)
  exact ⟨u,mem_filter.mpr ⟨mem_univ _,.inl m⟩,e⟩

omit cover sub in
include p in
theorem shared (rank : Rank F.2 (Fintype.card C) (fun _ => True))
    (h : ∀ x, x ∈ F.1 x) : (model F h).Bound (Fintype.card C) := by
  intro W cov
  letI := W.fin
  change _ ≤ (∑ v, (W.A v).card) + ∑ v, (W.B v).card
  rw [← sum_add_distrib]
  choose I s i d using fun k => Binary.independent W.J (need p W k)
  exact (countPalettes W.R (Q p W I) (projected p W cov I s i d)).trans
    (monoSum fun v _ => paid p W cov I s rank v)
end
end Relative.Shared
