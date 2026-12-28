import Relative.BinaryRepair
import Relative.Saturation

namespace Relative.Absorb
open Finset Saturation Binary
open scoped Classical
noncomputable section

variable {X C : Type} [Fintype C] [DecidableEq C]
def Full (c : X → C) (a : C) (s : Finset X) := ∀ x, c x = a → x ∈ s

/-- The completion rows are used only in rank comparisons.
They need not be selected occurrences. -/
structure Data (F : Frame X) (c : X → C) (b j : C) where
  ne : b ≠ j
  patch : X → Finset X
  mem : ∀ x, patch x ∈ F.2
  extendsRow : ∀ x, F.1 x ⊆ patch x
  supply : C → Finset X
  inside : ∀ k, supply k ∈ F.2
  fills : ∀ k, Full c k (supply k)
  other : ∀ x, c x ≠ b → Full c (c x) (patch x)
  spill : ∀ x, c x = b → ¬ Full c b (patch x) → Full c j (patch x)
  backward : ∀ y, c y = j → ∀ x, c x = b → ¬ Full c b (patch x) → x ∈ patch y
  witness : ∃ y, c y = j

variable {F : Frame X} {c : X → C} {b j : C}
variable (p : Data F c b j)

def Serves (S : Finset (Finset X)) (k : C) (f : X → C) :=
  ∀ x, f x = k → ∃ a ∈ S, x ∈ a

theorem budget (rank : Rank F.2 (Fintype.card C) (fun _ => True))
    (S : Finset (Finset X)) (inL : S ⊆ F.2) (T : Finset C)
    (done : ∀ k ∈ T, Serves S k c) (supply : C → Finset X)
    (mem : ∀ k, supply k ∈ F.2) (enough : ∀ k, Full c k (supply k)) :
    T.card ≤ S.card := by
  let L := univ \ T
  have h := rank (S ∪ L.image supply) (by
    refine union_subset inL ?_
    intro a m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact mem x) (by
      intro x _
      by_cases m : c x ∈ T
      · obtain ⟨a,t,u⟩ := done _ m x rfl
        exact ⟨a,mem_union_left _ t,u⟩
      exact ⟨_,mem_union_right _ (mem_image_of_mem supply
        (show c x ∈ L from mem_sdiff.mpr ⟨mem_univ _,m⟩)),enough _ _ rfl⟩)
  have t := h.trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have size : L.card + T.card = Fintype.card C :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans (card_univ)
  omega

variable (D : Stock X (Finset X))
def w (v : D.H) := (D.A v).card + (D.B v).card
def L (v : D.H) := (D.A v).image p.patch ∪ ((D.B v).filter (fun a => a ∈ F.2))
def P (v : D.H) := univ.filter (fun k => (∃ x ∈ D.A v, c x = k) ∨ Serves (L p D v) k c)
def N := @need D.H C D.fin _ D.J D.R (P p D) (w D) b

omit [Fintype C] [DecidableEq C] in
theorem lib (v : D.H) : L p D v ⊆ F.2 := by
  intro a m
  rcases mem_union.mp m with t|t
  · obtain ⟨x,_,rfl⟩ := mem_image.mp t
    exact p.mem x
  exact (mem_filter.mp t).2

omit [Fintype C] [DecidableEq C] in
theorem cost (v : D.H) : (L p D v).card ≤ w D v :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))

theorem chosen (v : D.H) (x : X) (m : x ∈ D.A v) : c x ∈ P p D v :=
  mem_filter.mpr ⟨mem_univ _,.inl ⟨x,m,rfl⟩⟩

omit [Fintype C] [DecidableEq C] in
theorem complete (v : D.H) (x : X) (m : x ∈ D.A v) (k : C)
    (t : Full c k (p.patch x)) : Serves (L p D v) k c :=
  fun _ h => ⟨_,mem_union_left _ (mem_image_of_mem p.patch m),t _ h⟩

theorem foreign (v : D.H) (k) (m : k ∈ P p D v) (n : k ≠ b) :
    Serves (L p D v) k c := by
  rcases (mem_filter.mp m).2 with ⟨x,t,rfl⟩|s
  · exact complete p D v x t _ (p.other x n)
  exact s

variable (rank : Rank F.2 (Fintype.card C) (fun _ => True))
include rank

theorem bad (v : D.H) (e : w D v < (P p D v).card) :
    ¬ Serves (L p D v) b c ∧ j ∈ P p D v ∧ ((P p D v).erase b).card ≤ w D v := by
  have no : ¬ (b ∈ P p D v → Serves (L p D v) b c) := by
    intro f
    apply Nat.not_le.mpr e
    refine (budget rank _ (lib p D v) (P p D v) ?_ p.supply p.inside p.fills).trans (cost p D v)
    intro k m
    by_cases r : k = b
    · subst k; exact f m
    exact foreign p D _ _ m r
  push Not at no
  obtain ⟨u,f⟩ := no
  refine ⟨f,?_,(budget rank _ (lib p D v) _ ?_ p.supply p.inside p.fills).trans (cost p D v)⟩
  · rcases (mem_filter.mp u).2 with ⟨x,t,r⟩|s
    · have z : ¬ Full c b (p.patch x) := fun l => f (complete p D _ x t b l)
      exact mem_filter.mpr ⟨mem_univ _,.inr (complete p D _ x t j (p.spill x r z))⟩
    exact (f s).elim
  · intro k m
    exact foreign p D _ _ (mem_erase.mp m).2 (mem_erase.mp m).1

def model (F : Frame X) (r : ∀ x, x ∈ F.1 x) : System X (Finset X) where
  f x y := y ∈ F.1 x
  g s x := s ∈ F.2 ∧ x ∈ s
  refl := r

variable {valid : ∀ x, x ∈ F.1 x} (cover : D.Cover (model F valid))
include cover

omit rank [Fintype C] [DecidableEq C] in
theorem missingRow (v : D.H) (hv : v ∈ D.R) (x : X)
    (n : ¬ ∃ a ∈ L p D v, x ∈ a) : ∃ u, D.J.Adj u v ∧ x ∈ D.A u := by
  rcases cover v hv x with ⟨y,t,s⟩|⟨a,t,s⟩|⟨u,e,d⟩
  · exact (n ⟨_,mem_union_left _ (mem_image_of_mem p.patch t),p.extendsRow _ s⟩).elim
  · exact (n ⟨a,mem_union_right _ (mem_filter.mpr ⟨t,s.1⟩),s.2⟩).elim
  exact ⟨u,D.J.symm e,d⟩

theorem source (v : D.H) (m : v ∈ N p D) (x : X) (xb : c x = b)
    (n : ¬ ∃ a ∈ L p D v, x ∈ a) :
    (∃ u, D.J.Adj u v ∧ w D u < (P p D u).card) ∧ ¬ Full c b (p.patch x) := by
  letI := D.fin
  obtain ⟨u,e,a⟩ := missingRow p D cover v (mem_filter.mp m).1 x n
  have high : w D u < (P p D u).card := by
    by_contra! l
    exact (mem_filter.mp m).2 ⟨u,.inr e,xb ▸ chosen p D u x a,l⟩
  exact ⟨⟨u,e,high⟩,fun s => (bad p D rank _ high).1 (complete p D _ x a b s)⟩

omit cover in
theorem gap (v : D.H) (m : v ∈ N p D) :
    ∃ x, c x = b ∧ ¬ ∃ a ∈ L p D v, x ∈ a := by
  letI := D.fin
  by_contra! n
  have s : Serves (L p D v) b c := n
  have le : (P p D v).card ≤ w D v :=
    Nat.le_of_not_lt fun t => (bad p D rank v t).1 s
  exact (mem_filter.mp m).2 ⟨v,self _ _,mem_filter.mpr ⟨mem_univ _,.inr s⟩,le⟩

theorem fit (v : D.H) (m : v ∈ N p D) :
    (insert b ((P p D v).erase j)).card ≤ w D v := by
  obtain ⟨y,t⟩ := p.witness
  let T := insert b ((P p D v).erase j)
  have absent : j ∉ T := by simp [T,p.ne.symm]
  have l := budget (c := c) rank (insert (p.patch y) (L p D v))
    (insert_subset (p.mem y) (lib p D v)) (insert j T) (by
      intro k mk x e
      by_cases r : k = j
      · exact ⟨_,mem_insert_self ..,p.other y (t ▸ p.ne.symm) x (e.trans (r.trans t.symm))⟩
      by_cases s : k = b
      · by_cases a : ∃ u ∈ L p D v, x ∈ u
        · obtain ⟨u,w',z⟩ := a;exact ⟨u,mem_insert_of_mem w',z⟩
        have xb := e.trans s
        exact ⟨_,mem_insert_self ..,p.backward y t x xb (source p D rank cover v m x xb a).2⟩
      have u := (mem_insert.mp ((mem_insert.mp mk).resolve_left r)).resolve_left s
      obtain ⟨u',w',z⟩ := foreign p D v k (mem_erase.mp u).2 s x e
      exact ⟨u',mem_insert_of_mem w',z⟩) p.supply p.inside p.fills
  rw [card_insert_of_notMem absent] at l
  have bnd := (l.trans (card_insert_le ..)).trans (Nat.add_le_add_right (cost p D v) 1)
  exact Nat.le_of_add_le_add_right bnd

theorem exclude (v : D.H) (m : v ∈ N p D) (y) (a : y ∈ D.A v) (t : c y = j) : False := by
  obtain ⟨x,r,n⟩ := gap p D rank v m
  exact n ⟨_,mem_union_left _ (mem_image_of_mem p.patch a),
    p.backward y t x r (source p D rank cover v m x r n).2⟩

omit cover in
include p in
theorem absorb (h : ∀ x, x ∈ F.1 x) : (model F h).Bound (Fintype.card C) := by
  intro W cov
  letI := W.fin
  change _ ≤ (∑ v, (W.A v).card) + ∑ v, (W.B v).card
  rw [← sum_add_distrib]
  apply repair W.J W.R (P p W) (w W) b j p.ne
  · exact fun v z => (bad p W rank v z).2
  · exact fit p W rank cov
  · intro v m
    obtain ⟨x,r,n⟩ := gap p W rank v m
    exact (source p W rank cov v m x r n).1
  · intro v a k _
    by_cases m : k ∈ P p W v
    · exact ⟨v,self _ _,m,.inl rfl⟩
    have no : ¬ Serves (L p W v) k c := fun g => m (mem_filter.mpr ⟨mem_univ _,.inr g⟩)
    unfold Serves at no
    push Not at no
    obtain ⟨x,r,n⟩ := no
    obtain ⟨u,e,z⟩ := missingRow p W cov v a x (fun ⟨s,t,q⟩ => n s t q)
    refine ⟨u,.inr e,r ▸ chosen p W u x z,.inr ?_⟩
    by_cases l : k = j
    · exact .inr fun d => exclude p W rank cov u d x z (r.trans l)
    exact .inl l
end
end Relative.Absorb
