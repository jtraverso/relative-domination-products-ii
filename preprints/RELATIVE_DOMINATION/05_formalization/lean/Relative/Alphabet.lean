import Relative.GOne
import Relative.Mix0
import Relative.Mix2
import Relative.Mix4
import Relative.Mix5
import Relative.Mix7
import Relative.Mix9
import Relative.Mix10
import Relative.Mix11
import Relative.Mix13
import Relative.Mix14
import Relative.Mix16

namespace Relative.Chip
open Bits Input Finset
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

def alphabet : List ℕ := [109, 234, 236, 237, 295, 311, 453, 469, 470, 549, 553, 581, 837, 853, 1068, 1312, 1320]
def maximal := entries.take 17
def blocks : List (List ℕ × List ℕ) := [
  ([109, 295], [640, 1040, 109, 295]),
  ([109, 311], [1024, 640, 109, 311]),
  ([109, 470], [512, 1024, 109, 470]),
  ([234, 295], [512, 1040, 234, 295]),
  ([234, 311], [512, 1024, 234, 311]),
  ([234, 453], [512, 1040, 234, 453]),
  ([234, 469], [512, 1024, 234, 469]),
  ([234, 549], [25, 1280, 234, 549]),
  ([234, 553], [1024, 316, 234, 553]),
  ([234, 581], [25, 1280, 234, 581]),
  ([234, 837], [15, 1040, 234, 837]),
  ([234, 853], [15, 1024, 234, 853]),
  ([236, 295], [512, 1040, 236, 295]),
  ([236, 311], [512, 1024, 236, 311]),
  ([236, 837], [15, 1040, 236, 837]),
  ([236, 853], [15, 1024, 236, 853]),
  ([237, 295], [512, 1040, 237, 295]),
  ([237, 311], [512, 1024, 237, 311]),
  ([237, 470], [512, 1024, 237, 470]),
  ([237, 837], [15, 1040, 237, 837]),
  ([237, 853], [15, 1024, 237, 853]),
  ([295, 553], [1040, 193, 295, 553]),
  ([311, 553], [1024, 193, 311, 553]),
  ([311, 1068], [98, 640, 311, 1068]),
  ([311, 1320], [98, 640, 311, 1320]),
  ([453, 549], [15, 1040, 453, 549]),
  ([453, 553], [15, 1040, 453, 553]),
  ([469, 549], [15, 1024, 469, 549]),
  ([469, 553], [15, 1024, 469, 553]),
  ([469, 1068], [15, 512, 469, 1068]),
  ([469, 1312], [15, 512, 469, 1312]),
  ([469, 1320], [15, 512, 469, 1320]),
  ([470, 549], [15, 1024, 470, 549]),
  ([470, 553], [15, 1024, 470, 553]),
  ([470, 581], [1024, 316, 470, 581]),
  ([470, 837], [1024, 316, 470, 837]),
  ([470, 853], [1024, 316, 470, 853]),
  ([470, 1068], [15, 512, 470, 1068]),
  ([470, 1312], [15, 512, 470, 1312]),
  ([470, 1320], [15, 512, 470, 1320]),
  ([853, 1068], [15, 384, 853, 1068]),
  ([853, 1312], [15, 384, 853, 1312]),
  ([853, 1320], [15, 384, 853, 1320])]

theorem tops : ∀ ys ∈ maximal, (system ys).Bound 5 := by
  intro ys h
  have e : ∀ xs ∈ maximal, xs = (entries[0]?.getD []) ∨
      xs = (entries[1]?.getD []) ∨
      xs = (entries[2]?.getD []) ∨
      xs = (entries[3]?.getD []) ∨
      xs = (entries[4]?.getD []) ∨
      xs = (entries[5]?.getD []) ∨
      xs = (entries[6]?.getD []) ∨
      xs = (entries[7]?.getD []) ∨
      xs = (entries[8]?.getD []) ∨
      xs = (entries[9]?.getD []) ∨
      xs = (entries[10]?.getD []) ∨
      xs = (entries[11]?.getD []) ∨
      xs = (entries[12]?.getD []) ∨
      xs = (entries[13]?.getD []) ∨
      xs = (entries[14]?.getD []) ∨
      xs = (entries[15]?.getD []) ∨
      xs = (entries[16]?.getD []) := by
    unfold maximal
    decide +kernel
  rcases e ys h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16

def selected (x : ℕ) := input 17 (alphabet.idxOf x)
def hasAll (s : List ℕ) := neg 17 (anyW s (fun x => neg 17 (selected x)))
def below (s : List ℕ) :=
  neg 17 (anyW alphabet (fun x => if x ∈ s then 0 else selected x))

theorem exhaust : (anyW blocks (fun b => hasAll b.1) ||| anyW maximal below) = full 17 :=
  by decide +kernel

theorem verifiedBlocks : ∀ b ∈ blocks,
    (∀ x ∈ b.1, x ∈ alphabet) ∧ b.1.length = 2 ∧
    Covers b.1 b.2.toFinset ∧ b.2.toFinset.card ≤ 4 := by
  unfold Covers
  decide +kernel

def Independent (ys : List ℕ) := ∀ b ∈ blocks, ¬ (∀ x ∈ b.1, x ∈ ys)
def RankFive (ys : List ℕ) := ∀ s, Covers ys s → 5 ≤ s.card

theorem extend (ys : List ℕ) (sub : ∀ x ∈ ys, x ∈ alphabet) (ind : Independent ys) :
    ∃ xs ∈ maximal, ∀ x ∈ ys, x ∈ xs := by
  obtain ⟨i,h,e⟩ := realize 17 (fun j => alphabet[j]?.getD 0 ∈ ys)
  have bit (x) (hx : x ∈ alphabet) : sat i (selected x) ↔ x ∈ ys := by
    have b := List.idxOf_lt_length_iff.mpr hx
    rw [selected,e _ b,List.getElem?_eq_getElem b,List.getElem_idxOf b]
    rfl
  have good := (fullSpec 17 i).mpr h
  rw [← exhaust,disj,anySpec,anySpec] at good
  rcases good with ⟨b,m,all⟩|⟨s,m,all⟩
  · rw [hasAll,invert h,anySpec] at all
    exfalso
    apply ind b m
    intro x hx
    apply (bit x ((verifiedBlocks b m).1 x hx)).mp
    by_contra no
    exact all ⟨x,hx,(invert h _).mpr no⟩
  · rw [below,invert h,anySpec] at all
    refine ⟨s,m,?_⟩
    intro x hx
    by_contra no
    exact all ⟨x,sub x hx,by rw [if_neg no];exact (bit x (sub x hx)).mpr hx⟩

theorem independentOfRank (ys : List ℕ) (r : RankFive ys) : Independent ys := by
  intro b m inc
  obtain ⟨_,_,⟨a,t⟩,le⟩ := verifiedBlocks b m
  have l := r b.2.toFinset ⟨fun x hx => List.mem_append.mpr
    ((List.mem_append.mp (a x hx)).imp id (inc x)),t⟩
  omega

theorem rankOfBound (ys : List ℕ) (h : (system ys).Bound 5) : RankFive ys := by
  intro s c
  have l := System.necessary _ _ h ∅ s (by
    intro x
    obtain ⟨i,t,p⟩ := c.2 x
    exact .inr ⟨i,t,c.1 i t,p⟩)
  simpa using l

theorem alphabetBound (ys : List ℕ) (sub : ∀ x ∈ ys, x ∈ alphabet)
    (ok : Independent ys) : (system ys).Bound 5 := by
  obtain ⟨xs,m,t⟩ := extend ys sub ok
  exact transferModel _ _ (fun x h => ⟨x,List.mem_append_right _ (t x h),fun _ a => a⟩)
    (tops xs m)

/-- In the original alphabet every obstruction is already a two-profile obstruction. -/
theorem classification (ys : List ℕ) (sub : ∀ x ∈ ys, x ∈ alphabet) :
    ((system ys).Bound 5 ↔ RankFive ys) ∧ (RankFive ys ↔ Independent ys) :=
  ⟨⟨rankOfBound ys,fun h => alphabetBound ys sub (independentOfRank ys h)⟩,
   ⟨independentOfRank ys,fun h => rankOfBound ys (alphabetBound ys sub h)⟩⟩

theorem distinctPairs : blocks.length = 43 ∧
    (blocks.map (fun b => b.1.toFinset)).Nodup ∧
    (∀ b ∈ blocks, b.1.toFinset.card = 2) ∧
    (∀ x ∈ alphabet, Independent [x]) := by
  unfold Independent
  decide +kernel

theorem exactFive (ys : List ℕ) (sub : ∀ x ∈ ys, x ∈ alphabet) (ok : Independent ys) :
    (∃ s, Covers ys s ∧ s.card = 5) ∧ (system ys).Bound 5 := by
  have upper : Covers [] {15,39,384,1040,576} := by unfold Covers; decide +kernel
  refine ⟨⟨_,⟨?_,upper.2⟩,by decide +kernel⟩,alphabetBound ys sub ok⟩
  intro i hi
  exact List.mem_append_left _ (by simpa using upper.1 i hi)

open Input List
set_option maxHeartbeats 80000000
set_option maxRecDepth 80000
instance (l : List ℕ) : Decidable (Independent l) := by unfold Independent; infer_instance
def independentB (l : List ℕ) := decide (Independent l)

def conflicts (x : ℕ) (b : List ℕ × List ℕ) :=
  if x ∈ b.1 then b.1.erase x else []
def neighbors (x : ℕ) := blocks.flatMap (conflicts x)
def clearOf (x : ℕ) (l : List ℕ) := l.all (fun y => decide (y ∉ neighbors x))

theorem pairShape : ∀ b ∈ blocks, ∀ x ∈ b.1,
    (∃ y ∈ conflicts x b, y ∈ b.1 ∧ y ≠ x) ∧
    (∀ y ∈ conflicts x b, ∀ z ∈ b.1, z = x ∨ z = y) := by decide +kernel

theorem prepend (x : ℕ) (l : List ℕ) :
    Independent (x::l) ↔ clearOf x l = true ∧ Independent l := by
  simp only [clearOf,List.all_eq_true,decide_eq_true_eq,neighbors,
    List.mem_flatMap]
  constructor
  · intro h
    constructor
    · rintro y hy ⟨b,m,p⟩
      have hx : x ∈ b.1 := by
        by_contra n
        simp [conflicts,n] at p
      apply h b m
      intro z t
      rcases (pairShape b m x hx).2 y p z t with rfl|rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hy
    · exact fun b m t => h b m fun y p => List.mem_cons_of_mem _ (t y p)
  · rintro ⟨a,h⟩ b m t
    by_cases hx : x ∈ b.1
    · obtain ⟨y,p,q,r⟩ := (pairShape b m x hx).1
      exact a y ((List.mem_cons.mp (t y q)).resolve_left r) ⟨b,m,p⟩
    · exact h b m fun y p => (List.mem_cons.mp (t y p)).resolve_left (fun e => hx (e ▸ p))

def enumerate : List ℕ → List (List ℕ)
  | [] => [[]]
  | x::xs =>
    let t := enumerate xs
    t ++ (t.filter (clearOf x)).map (List.cons x)

theorem enumSpec (xs : List ℕ) :
    enumerate xs = xs.sublists'.filter independentB := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    rw [enumerate,List.sublists'_cons,List.filter_append,ih]
    congr 1
    rw [List.filter_map,List.filter_filter]
    have e : (fun l => clearOf x l && independentB l) =
        independentB ∘ List.cons x := by
      funext l
      apply Bool.eq_iff_iff.mpr
      simp only [independentB,Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq,prepend]
    rw [e]

theorem census : (alphabet.sublists'.filter independentB).length = 1210 := by
  rw [← enumSpec]
  decide +kernel

theorem antichain : maximal.length = 17 ∧ maximal.Nodup ∧ alphabet.Nodup ∧
    (∀ xs ∈ maximal, xs <+ alphabet ∧ Independent xs ∧
      ∀ ys ∈ maximal, (∀ x ∈ xs, x ∈ ys) → xs = ys) := by
  unfold maximal
  decide +kernel

theorem productCensus :
    ∃ L : List (List ℕ), L.Nodup ∧ L.length = 1210 ∧
      ∀ ys, ys ∈ L ↔ ys <+ alphabet ∧ (system ys).Bound 5 := by
  refine ⟨_,(List.nodup_sublists'.mpr antichain.2.2.1).filter independentB,census,?_⟩
  intro ys
  rw [List.mem_filter,List.mem_sublists',independentB,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1,alphabetBound ys (fun _ p => h.1.subset p) h.2⟩
  · exact fun h => ⟨h.1,independentOfRank ys (rankOfBound ys h.2)⟩

theorem maximality (xs : List ℕ) (h : xs ∈ maximal)
    (ys : List ℕ) (s : ∀ x ∈ ys, x ∈ alphabet) (ok : (system ys).Bound 5)
    (inc : ∀ x ∈ xs, x ∈ ys) : ∀ y ∈ ys, y ∈ xs := by
  obtain ⟨zs,m,t⟩ := extend ys s (independentOfRank ys (rankOfBound ys ok))
  have eq := (antichain.2.2.2 xs h).2.2 zs m (fun x p => t x (inc x p))
  rw [eq]
  exact t

/-- Pairwise tests suffice, even when the input has more than two profiles. -/
theorem pairCriterion (ys : List ℕ) (sub : ∀ x ∈ ys, x ∈ alphabet) :
    (system ys).Bound 5 ↔ ∀ x ∈ ys, ∀ y ∈ ys, RankFive [x,y] := by
  constructor
  · intro h x hx y hy
    apply rankOfBound
    apply transferModel ys _ _ h
    intro i hi
    have p : i ∈ ys := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> assumption
    exact ⟨i,List.mem_append_right _ p,fun _ t => t⟩
  · intro h
    apply alphabetBound ys sub
    intro b m inc
    obtain ⟨x,y,e⟩ := List.length_eq_two.mp (verifiedBlocks b m).2.1
    rw [e] at inc
    exact independentOfRank _ (h x (inc x (by simp)) y (inc y (by simp))) b m
      (by rw [e];exact fun _ p => p)
open Finset SimpleGraph
theorem alphabetProduct (ys : List ℕ) (sub : ∀ x ∈ ys, x ∈ alphabet) (ok : RankFive ys)
    {V H : Type} [Fintype H] (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (label : V → X ⊕ ℕ)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim (Input.system ys).f (Input.system ys).g (label v) x) :
    5 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.productOfBound _ _ ((classification ys sub).1.mpr ok) G J U R label onto hor
end Relative.Chip
