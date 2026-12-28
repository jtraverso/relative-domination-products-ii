import Relative.Compact0
import Relative.Compact1
import Relative.Compact2
import Relative.Compact3
import Relative.Compact4
import Relative.Compact5
import Relative.Compact6
import Relative.Compact7
import Relative.Compact8
import Relative.Compact9
import Relative.Compact10
import Relative.Compact11
import Relative.CompactLower
namespace Relative.Compact
open Input Chip Bags Finset
set_option maxRecDepth 80000
set_option maxHeartbeats 250000000

def family := [bag0, bag1, bag2, bag3, bag4, bag5, bag6, bag7, bag8, bag9, bag10, bag11, bag12, bag13, bag14, bag15, bag16, bag17, bag18, bag19, bag20, bag21, bag22, bag23, bag24, bag25, bag26, bag27, bag28, bag29, bag30, bag31, bag32, bag33, bag34, bag35]
def lib (i : Fin 36) : List ℕ := family[i.val]!

theorem payAll : ∀ ys ∈ family, (system ys).Bound 5 := by
  simp only [family,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨pay0, pay1, pay2, pay3, pay4, pay5, pay6, pay7, pay8, pay9, pay10, pay11, pay12, pay13, pay14, pay15, pay16, pay17, pay18, pay19, pay20, pay21, pay22, pay23, pay24, pay25, pay26, pay27, pay28, pay29, pay30, pay31, pay32, pay33, pay34, pay35⟩

theorem pay (i : Fin 36) : (system (lib i)).Bound 5 := by
  apply payAll
  exact (show ∀ j, lib j ∈ family by decide +kernel) i

theorem dominate : ∀ ys ∈ entries, ∃ i : Fin 36, Down (lib i) ys := by
  unfold Down
  decide +kernel

theorem sharp : (∀ i, (system (lib i)).Bound 5) ∧
    (∀ ys ∈ entries, ∃ i, Down (lib i) ys) ∧
    ∀ (Z : Type) [Fintype Z] (L : Z → List ℕ), (∀ z, RankFive (L z)) →
      (∀ ys ∈ entries, ∃ z, Down (L z) ys) → 36 ≤ Fintype.card Z :=
  ⟨pay,dominate,fun Z _ => necessary Z⟩

theorem fresh : (system bag0).Bound 5 ∧ ∀ xs ∈ coverList, ¬ Down xs bag0 := by
  refine ⟨pay0,?_⟩
  unfold Down
  decide +kernel

theorem pairs : matrixCovers family = Bits.full 22 := by decide +kernel

theorem compose {a b c : List ℕ} (ab : Down a b) (bc : Down b c) : Down a c := by
  intro x m
  obtain ⟨y,t,r⟩ := bc x m
  obtain ⟨z,u,f⟩ := smaller _ _ ab y t
  exact ⟨_,u,fun i h => f i (r i h)⟩

def Covered (ys : List ℕ) := ∃ xs ∈ family, Down xs ys

theorem compactOfEntry {ys} (t : ys ∈ entries) : Covered ys := by
  obtain ⟨i,g⟩ := dominate ys t
  exact ⟨_,(show ∀ j, lib j ∈ family by decide +kernel) i,g⟩

theorem compress (ys : List ℕ) (h : Scope ys) (r : RankFive ys) : Covered ys := by
  have alpha (a : ∀ y ∈ ys, y ∈ alphabet) : Covered ys := by
    obtain ⟨xs,t,d⟩ := Chip.extend ys a (independentOfRank ys r)
    obtain ⟨zs,u,q⟩ := compactOfEntry (List.mem_of_mem_take t)
    exact ⟨zs,u,fun i m => q i (d i m)⟩
  rcases h with h|h
  swap
  · exact alpha h
  have copy (a b : ℕ) (eq : ys.toFinset = {a,b}) : Covered ys := by
    have inc (x : ℕ) : x ∈ ys ↔ x ∈ [a,b] := by
      rw [← List.mem_toFinset,eq]
      simp
    have rank : RankFive [a,b] := by
      intro s c
      apply r
      refine ⟨?_,c.2⟩
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp (c.1 x hx)).imp id (inc x).mpr)
    obtain ⟨xs,m,d⟩ := locateUsing family pairs a b rank
    exact ⟨xs,m,fun x t => d x ((inc x).mp t)⟩
  by_cases z : ys.toFinset.card = 0
  · have nil : ys = [] := by simpa using z
    subst ys
    exact alpha (by simp)
  by_cases one : ys.toFinset.card = 1
  · obtain ⟨a,g⟩ := card_eq_one.mp one
    exact copy a a (by simp [g])
  obtain ⟨a,b,_,e⟩ := card_eq_two.mp (show ys.toFinset.card = 2 by omega)
  exact copy a b e

/-- Discard all masks already supplied by the base or by another kept mask. -/
def ReducedScope (ys : List ℕ) :=
  ∃ zs, Scope zs ∧ Down zs ys ∧ Down ys zs

theorem rankMono {ys zs : List ℕ} (h : Down ys zs) (r : RankFive ys) : RankFive zs := by
  intro s cov
  have each (m : ℕ) : ∃ n, m ∈ s → n ∈ baseList ++ ys ∧
      ∀ i : Fin 11, m.testBit i.val = true → n.testBit i.val = true := by
    by_cases t : m ∈ s
    · obtain ⟨n,g,v⟩ := smaller _ _ h m (cov.1 _ t)
      exact ⟨n,fun _ => ⟨g,v⟩⟩
    exact ⟨0,fun v => (t v).elim⟩
  choose f hf using each
  refine (r (s.image f) ⟨?_,?_⟩).trans card_image_le
  · intro n hn
    obtain ⟨m,t,rfl⟩ := mem_image.mp hn
    exact (hf m t).1
  intro x
  obtain ⟨m,t,g⟩ := cov.2 x
  exact ⟨_,mem_image_of_mem _ t,(hf m t).2 _ g⟩

theorem ofCovered {ys} (h : Covered ys) : (system ys).Bound 5 := by
  obtain ⟨zs,t,d⟩ := h
  exact transferModel _ _ d (payAll zs t)

theorem criterion (ys : List ℕ) (h : ReducedScope ys) :
    ((system ys).Bound 5 ↔ RankFive ys) ∧ (RankFive ys ↔ Covered ys) := by
  have down (r : RankFive ys) : Covered ys := by
    obtain ⟨zs,k,d,w⟩ := h
    obtain ⟨xs,t,f⟩ := compress zs k (rankMono w r)
    exact ⟨xs,t,compose f d⟩
  exact ⟨⟨rankOfBound _,fun r => ofCovered (down r)⟩,down,fun t => rankOfBound _ (ofCovered t)⟩
end Relative.Compact
