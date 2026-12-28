import Relative.Inherit
import Relative.Frontier
namespace Relative.Input
open Finset

/-- The first eleven profiles are real. Allowing extra identical exterior copies
of real profiles does not strengthen the set of feasible costs. -/
def system (xs : List ℕ) : System (Fin 11) ℕ where
  f i x := (base (Fin.ofNat 17 i.val)).testBit x.val = true
  g m x := m ∈ baseList ++ xs ∧ m.testBit x.val = true
  refl := by decide +kernel

def Down (xs ys : List ℕ) := ∀ m ∈ ys,
  ∃ n ∈ baseList ++ xs, ∀ i : Fin 11, m.testBit i.val = true → n.testBit i.val = true

def original : List (List ℕ) :=
  [[109,853],[234,470],[236,470],[237,469],[237,549],[237,581],
   [295,1320],[311,1312],[453,1068],[453,1320],[549,1320],[553,853],[837,1320]]

theorem smaller (xs ys : List ℕ) (sub : Down xs ys) (m) (h : m ∈ baseList ++ ys) :
    ∃ n ∈ baseList ++ xs, ∀ i : Fin 11, m.testBit i.val = true → n.testBit i.val = true := by
  rcases List.mem_append.mp h with l|l
  · exact ⟨m,List.mem_append_left _ l,fun _ t => t⟩
  exact sub m l

theorem transferModel (xs ys : List ℕ) (sub : Down xs ys) (ok : (system xs).Bound 5) :
    (system ys).Bound 5 := by
  classical
  have all (m : ℕ) : ∃ n, ∀ i, (system ys).g m i → (system xs).g n i := by
    by_cases h : m ∈ baseList ++ ys
    · obtain ⟨n,g,t⟩ := smaller xs ys sub m h
      exact ⟨n,fun i f => ⟨g,t i f.2⟩⟩
    exact ⟨0,fun _ f => (h f.1).elim⟩
  choose f hf using all
  exact System.inheritBound (system ys) (system xs) 5 (fun _ _ h => h) (fun m => .inr (f m)) hf ok

theorem rankDown (xs ys : List ℕ) (hx : xs ∈ entries) (sub : Down xs ys)
    (s : Finset ℕ) (cov : Covers ys s) : 5 ≤ s.card := by
  have each (m : ℕ) : ∃ n, m ∈ s → n ∈ baseList ++ xs ∧
      ∀ i : Fin 11, m.testBit i.val = true → n.testBit i.val = true := by
    by_cases h : m ∈ s
    · obtain ⟨n,g,t⟩ := smaller xs ys sub m (cov.1 m h)
      exact ⟨n,fun _ => ⟨g,t⟩⟩
    exact ⟨0,fun t => (h t).elim⟩
  choose f hf using each
  refine ((five _ hx).2 (s.image f) ⟨?_,?_⟩).trans card_image_le
  · intro n hn
    obtain ⟨m,t,rfl⟩ := mem_image.mp hn
    exact (hf m t).1
  · intro x
    obtain ⟨m,t,g⟩ := cov.2 x
    exact ⟨_,mem_image_of_mem _ t,(hf m t).2 _ g⟩
def indices : List ℕ := [6,8,8,1,3,1,15,12,15,15,3,6,15]
def chosen (i : Fin 6) := (entries[[1,3,6,8,12,15][i.val]!]?).getD []
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
theorem hitOriginal : ∀ ys ∈ original, ∃ xs ∈ entries, Down xs ys := by
  have h : ∀ ys ∈ original, ∃ j ∈ indices, j < entries.length ∧ Down (entries[j]?.getD []) ys := by
    unfold Down
    decide +kernel
  intro ys hy
  obtain ⟨j,_,b,t⟩ := h ys hy
  exact ⟨_,by rw [List.getElem?_eq_getElem b]; exact List.getElem_mem b,t⟩

theorem thirteenRank : ∀ ys ∈ original, ∀ s, Covers ys s → 5 ≤ s.card := by
  intro ys h
  obtain ⟨xs,k,t⟩ := hitOriginal ys h
  exact rankDown _ _ k t

theorem thirteenExact (ys : List ℕ) (h : ys ∈ original) :
    (∃ s, Covers ys s ∧ s.card = 5) ∧ ∀ s, Covers ys s → 5 ≤ s.card := by
  refine ⟨?_,thirteenRank ys h⟩
  let s : Finset ℕ := {15,39,384,1040,576}
  have ok : Covers [] s := by unfold Covers;decide +kernel
  refine ⟨s,⟨?_,ok.2⟩,by decide +kernel⟩
  intro i hi
  exact List.mem_append_left _ (by simpa using ok.1 _ hi)

theorem thirteenBound (pass : ∀ xs ∈ entries, (system xs).Bound 5) :
    ∀ ys ∈ original, (system ys).Bound 5 := by
  intro ys h
  obtain ⟨xs,k,t⟩ := hitOriginal ys h
  exact transferModel _ _ t (pass xs k)


theorem chosenEntries : ∀ i, chosen i ∈ entries := by decide +kernel
theorem sixMaps : ∀ ys ∈ original, ∃ i, Down (chosen i) ys := by
  unfold Down
  decide +kernel

theorem sixSuffice (pass : ∀ i, (system (chosen i)).Bound 5) :
    ∀ ys ∈ original, (system ys).Bound 5 := by
  intro ys h
  obtain ⟨i,t⟩ := sixMaps ys h
  exact transferModel _ _ t (pass i)

/-- No rank-preserving superlibrary can dominate two different members of this list. -/
def anchor (i : Fin 6) : List ℕ :=
  [[109,853],[234,470],[237,469],[237,549],[295,1320],[311,1312]][i.val]!
def short : List (List ℕ) := [
  [15, 1024, 853, 234],
  [15, 1024, 853, 237],
  [15, 1024, 853, 237],
  [15, 384, 853, 1320],
  [15, 384, 853, 1312],
  [512, 1024, 234, 469],
  [15, 1024, 470, 549],
  [15, 512, 470, 1320],
  [15, 512, 470, 1312],
  [15, 1024, 469, 549],
  [15, 512, 469, 1320],
  [15, 512, 469, 1312],
  [512, 1040, 237, 295],
  [512, 1024, 237, 311],
  [98, 640, 1320, 311]]

theorem anchorMem : ∀ i, anchor i ∈ original := by decide +kernel
theorem clash : ∀ i j : Fin 6, i ≠ j →
    ∃ s : Finset ℕ, Covers (anchor i ++ anchor j) s ∧ s.card ≤ 4 := by
  have t : ∀ i j : Fin 6, i ≠ j → ∃ l ∈ short,
      Covers (anchor i ++ anchor j) l.toFinset ∧ l.toFinset.card ≤ 4 := by
    unfold Covers
    decide +kernel
  intro i j n
  obtain ⟨l,_,h⟩ := t i j n
  exact ⟨_,h⟩

theorem sixNecessary (Z : Type) [Fintype Z] (lib : Z → List ℕ)
    (rank : ∀ z s, Covers (lib z) s → 5 ≤ s.card)
    (dom : ∀ ys ∈ original, ∃ z, Down (lib z) ys) : 6 ≤ Fintype.card Z := by
  classical
  choose f hf using (fun i => dom (anchor i) (anchorMem i))
  have inj : Function.Injective f := by
    intro i j e
    by_contra n
    obtain ⟨s,c,small⟩ := clash i j n
    have both : Down (lib (f i)) (anchor i ++ anchor j) := by
      intro m h
      rcases List.mem_append.mp h with l|r
      · exact hf i m l
      · rw [e];exact hf j m r
    have each (m : ℕ) : ∃ b, m ∈ s → b ∈ baseList ++ lib (f i) ∧
        ∀ x : Fin 11, m.testBit x.val = true → b.testBit x.val = true := by
      by_cases h : m ∈ s
      · obtain ⟨b,t,u⟩ := smaller _ _ both m (c.1 _ h)
        exact ⟨b,fun _ => ⟨t,u⟩⟩
      exact ⟨0,fun t => (h t).elim⟩
    choose g hg using each
    have five : 5 ≤ (s.image g).card := by
      apply rank (f i)
      constructor
      · intro m h
        obtain ⟨b,t,rfl⟩ := mem_image.mp h
        exact (hg b t).1
      · intro x
        obtain ⟨b,t,u⟩ := c.2 x
        exact ⟨_,mem_image_of_mem _ t,(hg b t).2 x u⟩
    have low := five.trans card_image_le
    omega
  simpa using Fintype.card_le_of_injective f inj
end Relative.Input
