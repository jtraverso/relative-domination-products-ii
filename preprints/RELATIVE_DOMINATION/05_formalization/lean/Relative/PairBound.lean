import Relative.Packed
import Relative.TwoMasks
namespace Relative.Bags
open Bits Input Chip

theorem encodePair (a b : ℕ) :
    ∃ i < 2^22, (∀ x : Row, sat i (left x) ↔ a.testBit x.val = true) ∧
      ∀ x : Row, sat i (right x) ↔ b.testBit x.val = true := by
  obtain ⟨i,h,e⟩ := realize 22 (fun j =>
    if j < 11 then a.testBit j = true else b.testBit (j-11) = true)
  refine ⟨i,h,?_,?_⟩
  · intro x
    rw [left,e _ (by omega),if_pos x.isLt]
  · intro x
    rw [right,e _ (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem reachesSpec {i : ℕ} (h : i < 2^22) (g : Word) (l : List ℕ)
    (r : sat i (reaches g l)) (x : Row) :
    (∃ a ∈ l, a.testBit x.val = true) ∨ sat i (g x) := by
  rw [reaches,invert h,anySpec] at r
  by_cases t : ∃ a ∈ l, a.testBit x.val = true
  · exact .inl t
  right
  by_contra n
  exact r ⟨x,List.mem_finRange x,by rw [if_neg t,invert h];exact n⟩

theorem mapped {i : ℕ} (h : i < 2^22) (g : Word) (xs : List ℕ) (a : ℕ)
    (e : ∀ x : Row, sat i (g x) ↔ a.testBit x.val = true)
    (r : sat i (fits g xs)) :
    ∃ b ∈ baseList ++ xs, ∀ x : Row, a.testBit x.val = true → b.testBit x.val = true := by
  rw [fits,anySpec] at r
  obtain ⟨b,m,t⟩ := r
  rw [contained,invert h,anySpec] at t
  refine ⟨b,m,?_⟩
  intro x hx
  by_contra n
  exact t ⟨x,List.mem_finRange x,by rw [if_neg n];exact (e x).mpr hx⟩

theorem noShort (ys : List ℕ) (r : RankFive ys) (l : List ℕ)
    (small : l.length ≤ 4) (sub : ∀ a ∈ l, a ∈ baseList ++ ys)
    (cov : ∀ x : Row, ∃ a ∈ l, a.testBit x.val = true) : False := by
  have lo := r l.toFinset (by simpa only [Covers,List.mem_toFinset] using And.intro sub cov)
  have hi := List.toFinset_card_le (l := l)
  omega

def matrixCovers (L : List (List ℕ)) :=
  anyW three (reaches left) ||| anyW three (reaches right) |||
  anyW two (reaches both) ||| anyW L (fun xs => fits left xs &&& fits right xs)

theorem locateUsing (L : List (List ℕ)) (checked : matrixCovers L = full 22)
    (a b : ℕ) (r : RankFive [a,b]) :
    ∃ xs ∈ L, Down xs [a,b] := by
  obtain ⟨i,h,e,f⟩ := encodePair a b
  have no (g : Word) (q : ℕ) (m : q ∈ [a,b])
      (eq : ∀ x : Row, sat i (g x) ↔ q.testBit x.val = true) :
      ¬sat i (anyW three (reaches g)) := by
    rw [anySpec]
    rintro ⟨l,t,v⟩
    obtain ⟨u,d⟩ := threeOK l t
    apply noShort _ r (q::l) (by simp [u])
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_append_right _ m
      · exact List.mem_append_left _ (d _ hx)
    · intro x
      rcases reachesSpec h g l v x with ⟨y,my,c⟩|z
      · exact ⟨_,List.mem_cons_of_mem _ my,c⟩
      · exact ⟨q,List.mem_cons_self,(eq x).mp z⟩
  have ok := (fullSpec 22 i).mpr h
  rw [← checked,matrixCovers,disj,disj,disj] at ok
  rcases ok with ((s|s)|s)|s
  · exact (no left a (by simp) e s).elim
  · exact (no right b (by simp) f s).elim
  · rw [anySpec] at s
    obtain ⟨l,t,v⟩ := s
    obtain ⟨u,d⟩ := twoOK l t
    exfalso
    apply noShort _ r (a::b::l) (by simp [u])
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_left _ (d _ hx)
    · intro x
      rcases reachesSpec h both l v x with ⟨y,my,c⟩|z
      · exact ⟨y,by simp [my],c⟩
      rw [both,disj] at z
      exact z.elim (fun w => ⟨a,by simp,(e x).mp w⟩) (fun w => ⟨b,by simp,(f x).mp w⟩)
  · rw [anySpec] at s
    obtain ⟨xs,m,t⟩ := s
    rw [conj] at t
    refine ⟨xs,m,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact mapped h left xs _ e t.1
    · exact mapped h right xs _ f t.2

theorem locate (a b : ℕ) (r : RankFive [a,b]) :
    ∃ xs ∈ coverList, Down xs [a,b] := locateUsing coverList exhaustive a b r

theorem arbitraryPair (a b : ℕ) : (system [a,b]).Bound 5 ↔ RankFive [a,b] := by
  refine ⟨rankOfBound _,fun r => ?_⟩
  obtain ⟨xs,m,d⟩ := locate a b r
  exact transferModel _ _ d (allPacked _ m)

theorem atMostTwo (ys : List ℕ) (size : ys.toFinset.card ≤ 2)
    (r : RankFive ys) : (system ys).Bound 5 := by
  have copy (a b : ℕ) (eq : ys.toFinset = {a,b}) : (system ys).Bound 5 := by
    have inc (x : ℕ) : x ∈ ys ↔ x ∈ [a,b] := by
      rw [← List.mem_toFinset,eq]
      simp
    have rank : RankFive [a,b] := by
      intro s c
      apply r
      refine ⟨?_,c.2⟩
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp (c.1 x hx)).imp id (inc x).mpr)
    exact transferModel [a,b] ys (fun x m =>
      ⟨x,List.mem_append_right _ ((inc x).mp m),fun _ h => h⟩) ((arbitraryPair _ _).mpr rank)
  by_cases z : ys.toFinset.card = 0
  · have nil : ys = [] := by simpa using z
    subst ys
    exact (classification [] (by simp)).1.mpr r
  by_cases one : ys.toFinset.card = 1
  · obtain ⟨a,h⟩ := Finset.card_eq_one.mp one
    exact copy a a (by simp [h])
  obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp (show ys.toFinset.card = 2 by omega)
  exact copy a b e

def Scope (ys : List ℕ) := ys.toFinset.card ≤ 2 ∨ (∀ x ∈ ys, x ∈ alphabet)

/-- The rank test is sufficient and necessary in both branches of Theorem 2. -/
theorem rankCriterion (ys : List ℕ) (scope : Scope ys) :
    (system ys).Bound 5 ↔ RankFive ys :=
  ⟨rankOfBound ys,scope.elim (atMostTwo ys) (fun s => (classification ys s).1.mpr)⟩

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

theorem allEntries : ∀ ys ∈ entries, (system ys).Bound 5 := by
  have short : ∀ ys ∈ entries.drop 17, ys.length ≤ 2 := by decide +kernel
  intro ys h
  have r := (five ys h).2
  rw [← List.take_append_drop 17 entries] at h
  rcases List.mem_append.mp h with m|m
  · exact tops ys m
  · exact atMostTwo ys ((List.toFinset_card_le (l := ys)).trans (short ys m)) r

open Finset SimpleGraph
theorem rankFiveProduct (ys : List ℕ) (scope : Scope ys) (r : RankFive ys)
    {V H : Type} [Fintype H] (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (label : V → X ⊕ ℕ)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim (system ys).f (system ys).g (label v) x) :
    5 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.productOfBound _ _ ((rankCriterion ys scope).mpr r) G J U R label onto hor

/-- Arbitrarily many additional traces are allowed below one common library. -/
theorem downward (ys : List ℕ) (h : ∃ xs ∈ coverList, Down xs ys) : (system ys).Bound 5 := by
  obtain ⟨xs,m,d⟩ := h
  exact transferModel xs ys d (allPacked xs m)

theorem strictExtension : (system [23,27,1036,1044]).Bound 5 ∧
    (∀ xs ∈ entries, ¬ Down xs [23,27,1036,1044]) := by
  constructor
  · exact bound100
  · unfold Down
    decide +kernel

/-- Only base rows must cover the complement of the selected additions. -/
def ComplementTest (ys : List ℕ) :=
  ∀ D : Finset ℕ, (∀ d ∈ D, d ∈ ys) → D.card < 5 →
    ∀ A : Finset ℕ, (∀ a ∈ A, a ∈ baseList) →
      (∀ x : Row, (∀ d ∈ D, ¬ d.testBit x.val = true) → ∃ a ∈ A, a.testBit x.val = true) →
      5 - D.card ≤ A.card

theorem complement (ys : List ℕ) : RankFive ys ↔ ComplementTest ys := by
  constructor
  · intro r D sub _ A base cov
    have lo := r (A ∪ D) (by
      constructor
      · intro a m
        exact List.mem_append.mpr ((mem_union.mp m).imp (base a) (sub a))
      · intro x
        by_cases t : ∃ d ∈ D, d.testBit x.val = true
        · obtain ⟨d,m,b⟩ := t
          exact ⟨d,mem_union_right _ m,b⟩
        obtain ⟨a,m,b⟩ := cov x (fun d m p => t ⟨d,m,p⟩)
        exact ⟨a,mem_union_left _ m,b⟩)
    have hi := card_union_le A D
    omega
  · intro h s c
    let A := s.filter (fun a => a ∈ baseList)
    let D := s \ A
    have eq : D.card + A.card = s.card := card_sdiff_add_card_eq_card (filter_subset ..)
    by_cases small : D.card < 5
    · have sub : ∀ d ∈ D, d ∈ ys := by
        intro d t
        obtain ⟨m,n⟩ := mem_sdiff.mp t
        exact (List.mem_append.mp (c.1 d m)).resolve_left (fun p => n (mem_filter.mpr ⟨m,p⟩))
      have bound := h D sub small A (fun _ m => (mem_filter.mp m).2) (by
        intro x no
        obtain ⟨i,m,t⟩ := c.2 x
        exact ⟨i,by by_contra n; exact no i (mem_sdiff.mpr ⟨m,n⟩) t,t⟩)
      omega
    omega

theorem theoremTwo (ys : List ℕ) (h : Scope ys) :
    ((system ys).Bound 5 ↔ RankFive ys) ∧ (RankFive ys ↔ ComplementTest ys) :=
  ⟨rankCriterion ys h,complement ys⟩

end Relative.Bags
