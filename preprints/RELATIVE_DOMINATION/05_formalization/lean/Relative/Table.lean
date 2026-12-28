import Relative.Projection
namespace Relative
open Finset
open scoped Classical
variable {S X C H : Type*} [DecidableEq C] [Fintype C]

/-- The table uses row labels X, state identifiers S and colors C. -/
structure Table (S X C : Type*) where
  valid : S → Prop
  compat : S → S → Prop
  row : S → X → Prop
  hor : S → X → Prop
  col : X → C
  w : S → ℕ
  O : S → Finset C
  spare : ∀ a, (O a).card ≤ w a
  present : ∀ a x, row a x → col x ∈ O a
  pick : S → Finset C → C
  fill : S → Finset C → Finset C

namespace Table
variable (D : Table S X C)
noncomputable def need (a : S) := univ.filter (fun c => ∃ x, D.col x = c ∧ ¬ D.hor a x)
noncomputable def free (a : S) := univ \ (D.O a ∪ D.need a)
def exceptional (a : S) := D.w a < (D.O a).card + (D.free a).card
def admissible (a : S) (n : Finset C) := D.need a ⊆ n ∧ n ⊆ D.need a ∪ D.O a

def pool (b : S) (t : Finset C) (c : C) (a : S) :=
  D.valid a ∧ D.exceptional a ∧ D.compat a b ∧
  (∀ z ∈ D.free a, z ∉ D.fill b t) ∧ (∀ z ∈ D.O a, z ∉ t) ∧
  ∃ n, D.admissible a n ∧ D.O b ⊆ n ∧ D.pick a n = c

/-- Conditions checked only on the state library, independent of the right graph. -/
structure Pass : Prop where
  size : ∀ a, D.valid a → D.exceptional a →
    (D.O a).card + (D.free a).card ≤ D.w a + 1
  choose : ∀ a, D.valid a → D.exceptional a → ∀ n, D.admissible a n →
    D.pick a n ∈ D.O a ∧ D.pick a n ∈ n
  pair : ∀ a b, D.valid a → D.valid b → D.exceptional a → D.exceptional b →
    D.compat a b → (∀ c ∈ D.O a, c ∉ D.free b) → (∀ c ∈ D.O b, c ∉ D.free a) →
    1 < (D.free a ∩ D.free b).card
  localTest : ∀ b, D.valid b → ∀ t, t ⊆ D.free b → (D.O b).card + t.card ≤ D.w b →
    D.O b ⊆ D.fill b t ∧ t ⊆ D.fill b t ∧ (D.fill b t).card ≤ D.w b ∧
    ∀ c, c ∉ D.fill b t → (¬ ∃ a, D.pool b t c a) ∨
      ∃ x, D.col x = c ∧ ¬ D.hor b x ∧ ∀ a, D.pool b t c a → ¬ D.row a x

theorem applyTable [Fintype H] [Nonempty C] (ok : D.Pass)
    (J : SimpleGraph H) (R : Finset H) (A : H → S)
    (valid : ∀ v ∈ R, D.valid (A v))
    (compat : ∀ v ∈ R, ∀ u ∈ R, J.Adj v u → D.compat (A v) (A u))
    (supply : ∀ v ∈ R, ∀ x, ¬ D.hor (A v) x → ∃ u, J.Adj v u ∧ D.row (A u) x) :
    Fintype.card C * gamma (closed J) R ≤ ∑ v, D.w (A v) := by
  let O := fun v => D.O (A v)
  let W := fun v => D.w (A v)
  let N := fun v => univ.filter (fun c => ∃ u, J.Adj v u ∧ c ∈ O u)
  let T := fun v => univ \ (O v ∪ N v)
  let B := R.filter (fun v => W v < (O v).card + (T v).card)
  let Q := fun v => if v ∈ R then D.fill (A v) (T v) else O v
  have br : B ⊆ R := filter_subset ..
  have base (v) (h : v ∈ R) : D.need (A v) ⊆ N v := by
    intro c hc
    obtain ⟨x,hx,m⟩ := (mem_filter.mp hc).2
    obtain ⟨u,e,t⟩ := supply v h x m
    exact mem_filter.mpr ⟨mem_univ _,u,e,hx ▸ D.present _ _ t⟩
  have sub (v) (h : v ∈ R) : T v ⊆ D.free (A v) := by
    intro c hc
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_sdiff.mp hc).2
      (mem_union.mpr ((mem_union.mp e).imp id (fun t => base v h t)))⟩
  have exc (v) (b : v ∈ B) : D.exceptional (A v) :=
    Nat.lt_of_lt_of_le (mem_filter.mp b).2
      (Nat.add_le_add_left (card_le_card (sub v (br b))) _)
  have eq (v) (b : v ∈ B) : T v = D.free (A v) := by
    have le := sub v (br b)
    have step := ok.size _ (valid v (br b)) (exc v b)
    have lt : D.w (A v) < (D.O (A v)).card + (T v).card := (mem_filter.mp b).2
    exact eq_of_subset_of_card_le le (by omega)
  have ad (v) (b : v ∈ B) : D.admissible (A v) (N v) := by
    refine ⟨base v (br b),?_⟩
    intro c h
    by_contra d
    have m : c ∈ D.free (A v) := mem_sdiff.mpr ⟨mem_univ _,by rw [union_comm];exact d⟩
    rw [← eq v b] at m
    exact (mem_sdiff.mp m).2 (mem_union_right _ h)
  have avoid (v u) (e : J.Adj v u) (c) (m : c ∈ O u) : c ∉ T v :=
    fun t => (mem_sdiff.mp t).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,e,m⟩))
  have pay (v) (h : v ∈ R) (b : v ∉ B) :=
    ok.localTest _ (valid v h) (T v) (sub v h)
      (Nat.le_of_not_lt fun z => b (mem_filter.mpr ⟨h,z⟩))
  let L : Plan H C := {
    E := J.Adj, symm := fun _ _ e => J.symm e, irr := J.loopless
    R := R, B := B, O := O, T := T, Q := Q, cost := W
    s := fun v => D.pick (A v) (N v)
    good := by
      intro v b
      by_cases h : v ∈ R
      · simp only [Q,if_pos h]
        exact ⟨(pay v h b).1,(pay v h b).2.2.1⟩
      · simp only [Q,if_neg h];exact ⟨Subset.rfl,D.spare _⟩
    need := by
      intro v h b; simp only [Q,if_pos h];exact (pay v h b).2.1
    disjoint := fun _ _ _ m t => (mem_sdiff.mp t).2 (mem_union_left _ m)
    deficit := by
      intro v b; rw [eq v b];exact ok.size _ (valid _ (br b)) (exc v b)
    sacrifice := by
      intro v b
      have k := ok.choose _ (valid _ (br b)) (exc v b) _ (ad v b)
      exact ⟨k.1,(mem_filter.mp k.2).2⟩
    visible := by
      intro v _ c
      by_cases h : c ∈ O v ∪ N v
      · exact Or.inr ((mem_union.mp h).imp id (fun (g : c ∈ N v) => (mem_filter.mp g).2))
      · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    overlap := by
      intro v b u d e
      rw [eq v b,eq u d]
      apply ok.pair _ _ (valid _ (br b)) (valid _ (br d)) (exc _ b) (exc _ d)
        (compat _ (br b) _ (br d) e)
      · rw [← eq u d]; exact avoid _ _ (J.symm e)
      · rw [← eq v b]; exact avoid _ _ e }
  apply L.project
  intro v h b c q
  have hv : v ∈ R := h
  have n : c ∉ D.fill (A v) (T v) := by
    change c ∉ Q v at q
    simpa only [Q,if_pos hv] using q
  apply L.receiver (fun u => D.row (A u)) (fun u => D.hor (A u)) D.col supply
    (fun u => D.present (A u)) v h b c q (fun u => D.pool (A v) (T v) c (A u))
  · intro u e _ loss
    obtain ⟨bu,lost,no⟩ := loss
    refine ⟨valid _ (br bu),exc u bu,compat _ (br bu) v hv (J.symm e),?_,
      avoid v u e, N u,ad _ bu,?_,lost⟩
    · intro z hz ht
      rw [← eq u bu] at hz
      apply no
      refine ⟨z,hz,v,J.symm e,b,?_⟩
      change z ∈ Q v; simp only [Q,if_pos hv];exact ht
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _,v,J.symm e,hz⟩
  · rcases (pay v hv b).2.2.2 c n with none|⟨x,t,k,f⟩
    · exact Or.inl fun ⟨u,m⟩ => none ⟨_,m⟩
    · exact Or.inr ⟨x,t,k,fun u => f (A u)⟩
end Table
end Relative
