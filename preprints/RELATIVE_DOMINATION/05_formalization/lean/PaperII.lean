import Arbitrary
import StaticRules
import Separation

namespace Relative.PaperII
open Finset Saturation Packets.Middle
open scoped Classical
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- The actual finite partition used in the nine-row proof. -/
theorem partition :
    removed.length = 48 ∧ paid.length = 128 ∧ Packets.Middle.remaining = [80] ∧
    (removed ++ paid ++ Packets.Middle.remaining).Nodup ∧
    (∀ i : Idx, i ∈ removed ∨ i ∈ paid ∨ i ∈ Packets.Middle.remaining) := by
  refine ⟨?_,?_,rfl,?_,cover⟩ <;> decide +kernel

theorem printedRows : (List.finRange 8).map (row 80) =
    [31,99,101,105,145,46,78,144] := by decide +kernel

/-- Isolate the precise finite verification used by the article. -/
theorem reduction
    (last : ∀ (F : Frame X9) (x : X9) (p : Position F x 80),
      (sys F p.h.1).Bound 4) : Claim 9 := by
  apply finiteGate.mpr
  intro k hk
  have eq : k = 80 := by simpa [Packets.Middle.remaining] using hk
  subst k
  intro F h _ x a t _ _ _ e m
  have l : 2 ≤ (K F x).card := by
    rcases t with ⟨_,u,_⟩|⟨_,u,_⟩ <;> omega
  exact last F x ⟨h,iso _ (by simp [a.1]),e,m,l,fun y w z v => a.2.2.2.2 y w z v⟩

theorem nine : Claim 9 := reduction fun _ _ p => split80 p

/-- Direct check of the base with no optional exterior masks. -/
theorem baseRank : Chip.RankFive [] := by
  intro S cov
  have atBase : ∀ m ∈ S, ∃ i, base i = m := by
    have all : ∀ m ∈ Input.baseList, ∃ i, base i = m := by decide +kernel
    exact fun m h => all m (by simpa using cov.1 m h)
  let sub := S.attach.image (fun m => (atBase m.val m.property).choose)
  refine (safeSound _ _ _ _ sub baseOK ?_).trans (card_image_le.trans (by simp))
  intro x h
  have lt : x < 11 := by
    simp at h
    omega
  obtain ⟨m,b,a⟩ := cov.2 ⟨x,lt⟩
  exact Or.inr ⟨_,mem_image_of_mem _ (mem_attach S ⟨m,b⟩),by
    change (base (atBase m b).choose).testBit x = true
    rw [(atBase m b).choose_spec]
    exact a⟩

theorem five : (Input.system []).Bound 5 ∧
    ∀ k, (Input.system []).Bound k → k ≤ 5 :=
  ⟨(FreeFive.unrestricted []).mpr baseRank,fun _ => Compact.fiveLimit []⟩

theorem four : (Four.sys Four.example4).Bound 4 ∧
    ∀ k, (Four.sys Four.example4).Bound k → k ≤ 4 :=
  ⟨Four.works,fun _ => Four.fourLimit _⟩

/-- Equalities for the integer cross products in the comparison. -/
theorem strictGap : 4 * 8 < 39 ∧ 39 < 5 * 8 := by decide
open SimpleGraph

/-- A smaller witness can be extended inside the target set. -/
theorem extendWitness {V H : Type} (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (A : Finset V) (sub : A ⊆ U)
    (small : A.card ≤ 9) (large : 9 ≤ U.card) (rank : 4 ≤ gamma (closed G) A) :
    4 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  obtain ⟨X,a,b,c⟩ := exists_subsuperset_card_eq sub small large
  apply nineWitness G J U R X b c
  obtain ⟨D,e,h⟩ := gamma_realized (self G) X
  rw [← e]
  exact rank.trans (gamma_le (D := D) (N := closed G) (fun x m => h x (a m)))

/-- The ordinary domination specialization has no order bound on the ambient factor. -/
theorem fullProduct {V H : Type} [Fintype V] [Fintype H]
    (G : SimpleGraph V) (J : SimpleGraph H) (A : Finset V)
    (size : A.card = 9) (rank : 4 ≤ gamma (closed G) A)
    (g : gamma (closed G) univ = 4) :
    gamma (closed G) univ * gamma (closed J) univ ≤
      gamma (closed (G □ J)) univ := by
  rw [g]
  simpa using nineWitness G J univ univ A (subset_univ _) size rank

/-- The sharp stock uses only two real providers and two genuine exterior traces. -/
def chosen : Finset (Fin 11 ⊕ ℕ) :=
  {.inl 1, .inl 7, .inr 1040, .inr 576}

theorem sharpBase {H : Type} (R : Finset H) :
    (chosen ×ˢ R).card = 4 * R.card ∧
    (Input.system []).repairCost (⊥ : SimpleGraph H) R (chosen ×ˢ R) = R.card := by
  have hit : ∀ y : Fin 11, (∃ i ∈ chosen,
      Sum.elim (Input.system []).f (Input.system []).g i y) ↔ y ≠ 3 := by
    simp only [chosen, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    simp only [Input.system, Sum.elim_inl, Sum.elim_inr]
    decide +kernel
  exact ⟨by rw [card_product, show chosen.card = 4 by decide +kernel],
    (sharpRepair _ chosen 3 hit R).2⟩

/-- Incidences drawn in Figure 1. Each undirected edge is listed once. -/
def joins (E : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  i == j || E.contains (i,j) || E.contains (j,i)

theorem drawing :
    (∀ i j : Fin 11, (base (Fin.ofNat 17 i.val)).testBit j.val =
      joins [(0,1),(1,2),(2,0),(0,3),(3,4),(1,5),(5,6),(7,8)] i.val j.val) ∧
    (∀ i j : Fin 8, (row 80 i).testBit j.val =
      joins [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,6),(3,5),(3,6),(4,7)] i.val j.val) := by
  decide +kernel

theorem decoded :
    (∀ i : Fin 6, ∀ j : Fin 11, (base (Fin.ofNat 17 (11+i.val))).testBit j.val =
      ([[7,9],[8,10],[4,10],[6,9],[0,6,7],[2,3,4,5,8]] : List (List ℕ))[i.val]!.contains j.val) ∧
    (∀ i : Fin 4, ∀ j : Fin 11, ([1,48,1408,512] : List ℕ)[i.val]!.testBit j.val =
      ([[0],[4,5],[7,8,10],[9]] : List (List ℕ))[i.val]!.contains j.val) := by
  decide +kernel


def tailSize {n : ℕ} : ShapeTree.Tree n → ℕ
  | .cut _ _ a b => tailSize a + tailSize b
  | _ => 1

theorem tailLeaves : tailSize SevenTree.certificate = 617 := by decide +kernel

def realSize : NineCheck.Branch → ℕ
  | .cut _ _ a b => realSize a + realSize b
  | _ => 1

theorem realLeaves : realSize NineCheck.search = 1808 := by decide +kernel

def guardSize : Packets.Branch → ℕ
  | .cut _ _ a b => guardSize a + guardSize b
  | _ => 1

theorem guardLeaves : guardSize Packets.fullTree = 1275 := by decide +kernel

def shortSize : Packets.Short.Node → ℕ
  | .cut _ _ a b => shortSize a + shortSize b
  | _ => 1

theorem shortLeaves : shortSize Packets.Short.fullTree = 6812 := by decide +kernel

def duoSize : Packets.Duo.Node → ℕ
  | .cut _ _ a b => duoSize a + duoSize b
  | _ => 1

theorem duoLeaves : duoSize Packets.Duo.fullTree = 8127 := by decide +kernel

def middleSize : Packets.Middle.Node → ℕ
  | .cut _ _ a b => middleSize a + middleSize b
  | _ => 1

theorem middleLeaves : middleSize Packets.Middle.fullTree = 10995 := by decide +kernel

theorem eightLeaves : tailSize Eight.allCases = 7844 := by decide +kernel

/-- The one-column test counts the selected real and exterior labels separately. -/
def OneColumn {Y : Type} (g : Y → Fin 11 → Prop) : Prop :=
  ∀ A : Finset (Fin 11), ∀ E : Finset Y,
    (∀ x, (∃ i ∈ A, (FreeFive.sys g).f i x) ∨ ∃ j ∈ E, g j x) → 5 ≤ A.card + E.card

/-- The six displayed exterior suppliers suffice. The other eleven may be real. -/
theorem sixExterior {Y : Type} (g : Y → Fin 11 → Prop)
    (six : ∀ m ∈ ([640,1280,1040,576,193,316] : List ℕ),
      ∃ y, ∀ x : Fin 11, m.testBit x.val = true → g y x) :
    (FreeFive.sys g).Bound 5 ↔ OneColumn g := by
  refine ⟨(FreeFive.sys g).necessary 5, ?_⟩
  intro rank
  apply FreeFive.bound
  intro E l sub lt
  by_contra! bad
  have split : ∀ j ∈ Input.baseList, (∃ i : Fin 11, j = FreeFive.base i) ∨
      j ∈ ([640,1280,1040,576,193,316] : List ℕ) := by decide +kernel
  have lift : ∀ j : ℕ, ∃ y : Fin 11 ⊕ Y, j ∈ l → ∀ x : Fin 11,
      j.testBit x.val = true → Sum.elim (FreeFive.sys g).f g y x := by
    intro j
    by_cases m : j ∈ l
    · rcases split _ (sub _ m) with ⟨i,rfl⟩|s
      · exact ⟨.inl i,fun _ _ t => t⟩
      obtain ⟨y,hy⟩ := six _ s
      exact ⟨.inr y,fun _ => hy⟩
    exact ⟨.inl 0,fun h => (m h).elim⟩
  choose f hf using lift
  let W := l.toFinset.image f
  have lo := rank W.toLeft (W.toRight ∪ E) (by
    intro x
    by_cases b : ∃ j ∈ E, g j x
    · obtain ⟨j,m,t⟩ := b
      exact .inr ⟨j,mem_union_right _ m,t⟩
    obtain ⟨j,m,t⟩ := bad x (by simpa using b)
    have z := hf j m x t
    have y : f j ∈ W := mem_image_of_mem _ (List.mem_toFinset.mpr m)
    cases e : f j with
    | inl i =>
      rw [e] at y z
      exact .inl ⟨i,mem_toLeft.mpr y,z⟩
    | inr a =>
      rw [e] at y z
      exact .inr ⟨a,mem_union_left _ (mem_toRight.mpr y),z⟩)
  have h : W.toLeft.card + W.toRight.card = W.card := card_toLeft_add_card_toRight
  have b := card_union_le W.toRight E
  have w : W.card ≤ l.length := card_image_le.trans (List.toFinset_card_le ..)
  omega

/-- An upper witness on the indexed system, with no exterior copies of real rows. -/
theorem indexedFive {Y : Type} (g : Y → Fin 11 → Prop)
    (six : ∀ m ∈ ([640,1280,1040,576,193,316] : List ℕ),
      ∃ y, ∀ x : Fin 11, m.testBit x.val = true → g y x) :
    (FreeFive.sys g).Bound 5 ↔ OneColumn g ∧
      ∃ A : Finset (Fin 11), ∃ E : Finset Y, A.card + E.card = 5 ∧
        ∀ x, (∃ i ∈ A, (FreeFive.sys g).f i x) ∨ ∃ j ∈ E, g j x := by
  rw [sixExterior g six]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  obtain ⟨a,ha⟩ := six 1040 (by decide)
  obtain ⟨b,hb⟩ := six 576 (by decide)
  let A : Finset (Fin 11) := {0,1,7}
  let E : Finset Y := {a,b}
  have cov : ∀ x, (∃ i ∈ A, (FreeFive.sys g).f i x) ∨ ∃ j ∈ E, g j x := by
    have c : ∀ x : Fin 11, (∃ i ∈ ({0,1,7} : Finset (Fin 11)), (FreeFive.base i).testBit x.val = true)
        ∨ (1040 : ℕ).testBit x.val = true ∨ (576 : ℕ).testBit x.val = true := by decide +kernel
    intro x
    rcases c x with r|s|t
    · exact .inl r
    · exact .inr ⟨a,by simp [E],ha x s⟩
    · exact .inr ⟨b,by simp [E],hb x t⟩
  refine ⟨A,E,?_,cov⟩
  have m := h A E cov
  have n : A.card = 3 := by decide
  have p : E.card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le a ({b} : Finset Y)
  omega

end
end Relative.PaperII
