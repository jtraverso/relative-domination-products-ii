import NoIsolates
import TwoCenters
import SevenCritical
import SixCritical

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
def LastCases (F : Frame X9) (x : X9) :=
    (T F x = ∅ ∧ (K F x).card = 8) ∨
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 7)

theorem oneIsolateGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → LastCases F x →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [residualIsolates]
  constructor
  · intro p F h a x b c
    apply p F h a (.inr (.inr ⟨x,b,c⟩))
    rw [b.1]
    exact singleton_nonempty _
  intro p F h a d z D f l s
  rcases d with e|⟨e,_⟩|⟨x,b,c⟩
  · rw [e] at z;exact (not_nonempty_empty z).elim
  · exact twoIsolates h e
  exact p F h a x b c D f l s

theorem evenOrMany {F : Frame X9} (h : Saturated F) (n : (isolated F).card ≠ 1) :
    (sys F h.1).Bound 4 := by
  by_cases a : (isolated F).card = 0
  · exact noIsolates h (card_eq_zero.mp a)
  by_cases b : (isolated F).card = 2
  · exact twoIsolates h b
  exact threeIsolated h (by omega)
/-- Every supported set away from the isolate has a real edge leaving it. -/
def Escape (F : Frame X9) (x : X9) :=
  ∀ Z ∈ F.2, x ∉ Z → Z.Nonempty → ∃ y ∈ Z, ∃ z ∈ F.1 y, z ∉ Z

theorem escapeOrPaid {F : Frame X9} (h : Saturated F) {x} (m : Single F x) :
    Escape F x ∨ (sys F h.1).Bound 4 := by
  by_cases a : Escape F x
  · exact .inl a
  unfold Escape at a
  push Not at a
  obtain ⟨Z,t,u,v,g⟩ := a
  exact .inr (cutBlock h (show x ∈ isolated F by simp [m.1]) u
    ⟨v,t,fun i b _ e => g i b _ e⟩)

theorem realExit {F : Frame X9} (h : Saturated F) {x} (m : Single F x)
    (a : Escape F x) {y} (d : y ≠ x) :
    ∃ z ∈ F.1 y, ∃ w ∈ F.1 z, w ∉ F.1 y := by
  apply a _ (h.1.2.2.1 y) _ ⟨_,h.1.1 y⟩
  intro b
  have q := h.1.2.1 _ _ b
  rw [iso _ (show x ∈ isolated F by simp [m.1]),mem_singleton] at q
  exact d q

def Limits {Y : Type} [Fintype Y] (F : Frame Y) (x : Y) :=
  T F x = ∅ → (∀ a ∈ F.2, (K F x ∩ a).card ≤ 4) ∧
    (∀ a ∈ F.2, ∀ b ∈ F.2, (K F x ∩ (a ∪ b)).card ≤ 6)

theorem limits {Y : Type} [Fintype Y] {F : Frame Y} (h : Saturated F) (s : Sparse F) (x : Y) (size : Fintype.card Y = 9) :
    Limits F x := by
  intro t
  have n := splitSize F x
  rw [t,card_empty] at n
  rw [size] at n
  constructor
  · intro a m
    have u := missingFour h s (x := x) m (by simp [t])
    have e := card_sdiff_add_card_inter (K F x) a
    omega
  intro a m b p
  by_contra! high
  have e := card_sdiff_add_card_inter (K F x) (a ∪ b)
  have u := red h (show K F x \ (a ∪ b) ⊆ K F x from sdiff_subset) (by omega)
  have l := pairs h.1 m p _ (singleton_subset_iff.mpr u) (by
    intro y q
    refine ⟨_,mem_singleton_self _,?_⟩
    by_cases d : y = x
    · exact mem_insert.mpr (.inl d)
    have k : y ∈ K F x := by
      by_contra v
      have w : y ∈ T F x := mem_filter.mpr ⟨mem_univ _,d,v⟩
      simp [t] at w
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨k,q⟩))
  rw [card_singleton] at l
  contradiction

theorem escapeGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → LastCases F x → Escape F x → Limits F x →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [oneIsolateGate]
  constructor
  · exact fun p F h a x b c _ _ => p F h a x b c
  intro p F h a x b c D f l s
  exact (escapeOrPaid h b).elim (fun e => p F h a x b c e (limits h a.1 x rfl) D f l s) id

theorem patternGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → LastCases F x → Escape F x → Limits F x →
    (∀ c, ¬ Packets.Pattern F c) →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [escapeGate]
  constructor
  · exact fun r F h a x m q e l _ => r F h a x m q e l
  intro r F h a x m q e l D f d s
  by_cases t : ∃ c, Packets.Pattern F c
  · obtain ⟨c,b⟩ := t
    exact Packets.guarded h.1 b
  exact r F h a x m q e l (fun c b => t ⟨c,b⟩) D f d s

theorem criticalOutside {Y : Type} [Fintype Y] {F : Frame Y} {x}
    (t : T F x = ∅) (s : Fintype.card Y = 9) :
    K F x = Packets.outside x ∧
    (∀ y ∈ Packets.outside x, ({x,y} : Finset Y) ∈ F.2) ∧
    (Packets.outside x).card = 8 := by
  have eq : K F x = Packets.outside x := by
    ext y
    constructor
    · exact fun b => mem_erase.mpr ⟨(mem_filter.mp b).2.1,mem_univ _⟩
    intro b
    by_contra f
    have a : y ∈ T F x := mem_filter.mpr ⟨mem_univ _,(mem_erase.mp b).1,f⟩
    simp [t] at a
  refine ⟨eq,?_,?_⟩
  · intro y b
    rw [← eq] at b
    exact (mem_filter.mp b).2.2
  rw [Packets.outside,card_erase_of_mem (mem_univ _),card_univ,s]

theorem criticalData {F : Frame X9} (h : Saturated F) {x} (m : Single F x)
    (e : Escape F x) (l : Limits F x) (n : ∀ c, ¬ Packets.Pattern F c)
    (t : T F x = ∅) : Packets.AllCritical F x := by
  obtain ⟨eq,r,size⟩ := criticalOutside t (by rfl)
  obtain ⟨u,v⟩ := l t
  rw [eq] at u v
  refine ⟨h,iso _ (by simp [m.1]),?_,?_,fun i => u _ (h.1.2.2.1 i),
    fun i j => v _ (h.1.2.2.1 i) _ (h.1.2.2.1 j),fun _ d => realExit h m e d,n⟩
  · exact r
  exact size

theorem criticalRing {F : Frame X9} (h : Saturated F) {x} (m : Single F x)
    (e : Escape F x) (l : Limits F x) (n : ∀ c, ¬ Packets.Pattern F c)
    (t : T F x = ∅) : Packets.Ring F x := by
  exact Packets.ringOfCritical (criticalData h m e l n t)

theorem ringGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → LastCases F x → Escape F x → Limits F x →
    (∀ c, ¬ Packets.Pattern F c) → (T F x = ∅ → Packets.Ring F x) →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [patternGate]
  constructor
  · exact fun r F h a x m q e l n _ => r F h a x m q e l n
  intro r F h a x m q e l n
  exact r F h a x m q e l n (criticalRing h m e l n)
theorem emptyTail {F : Frame X9} (h : Saturated F) {x} (a : x ∈ isolated F)
    (t : T F x = ∅) : (sys F h.1).Bound 4 := by
  by_cases s : Sparse F
  swap
  · exact packed h.1 s
  by_cases z : (isolated F).card = 1
  swap
  · exact evenOrMany h z
  obtain ⟨y,q⟩ := card_eq_one.mp z
  have eq : x = y := mem_singleton.mp (q ▸ a : x ∈ ({y} : Finset X9))
  subst y
  obtain ⟨i,d⟩ := exists_ne x
  have m : Single F x := ⟨q,core h a d,fun _ => coreTail h a,
    fun _ b u => avoids h b u,fun _ b _ f => bluePairs h s b f⟩
  rcases escapeOrPaid h m with e|b
  swap
  · exact b
  by_cases g : ∃ c, Packets.Pattern F c
  · obtain ⟨c,w⟩ := g
    exact Packets.guarded h.1 w
  exact Packets.fullCore (criticalData h m e (limits h s x rfl) (fun c w => g ⟨c,w⟩) t)

def ShortCases (F : Frame X9) (x : X9) :=
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 7)

theorem shortGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → ShortCases F x → Escape F x →
    (∀ c, ¬ Packets.Pattern F c) →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [patternGate]
  constructor
  · exact fun r F h a x m q e => r F h a x m (.inr q) e (limits h a.1 x rfl)
  intro r F h a x m q e _ n D f d j
  rcases q with ⟨t,_⟩|l
  · exact emptyTail h (show x ∈ isolated F by simp [m.1]) t
  exact r F h a x m l e n D f d j

theorem gapSuppliers {Y : Type} [Fintype Y] {F : Frame Y} {x t : Y}
    (d : T F x = {t}) (y : Y) (a : y ∈ Packets.outside x) (b : y ≠ t) :
    ({x,y} : Finset Y) ∈ F.2 := by
  have h := (mem_erase.mp a).1
  by_contra n
  have q : y ∉ K F x := fun m => n (mem_filter.mp m).2.2
  have p : y ∈ T F x := mem_filter.mpr ⟨mem_univ _,h,q⟩
  exact b (mem_singleton.mp (d ▸ p : y ∈ ({t} : Finset Y)))

theorem outsideEight {Y : Type} [Fintype Y] (x : Y) (n : Fintype.card Y = 9) :
    (Packets.outside x).card = 8 := by
  rw [Packets.outside,card_erase_of_mem (mem_univ _),card_univ,n]

theorem activeIntersection {Y : Type} [Fintype Y] (x : Y) (S : Finset Y) :
    (Packets.outside x ∩ S).card ≤ S.card := card_le_card inter_subset_right

theorem oneTail {F : Frame X9} (h : Saturated F) {x} (a : x ∈ isolated F)
    (d : (T F x).card = 1) : (sys F h.1).Bound 4 := by
  by_cases s : Sparse F
  swap
  · exact packed h.1 s
  by_cases z : (isolated F).card = 1
  swap
  · exact evenOrMany h z
  obtain ⟨y,q⟩ := card_eq_one.mp z
  have eq : x = y := mem_singleton.mp (q ▸ a : x ∈ ({y} : Finset X9))
  subst y
  obtain ⟨i,g⟩ := exists_ne x
  have m : Single F x := ⟨q,core h a g,fun _ => coreTail h a,
    fun _ b u => avoids h b u,fun _ b _ f => bluePairs h s b f⟩
  rcases escapeOrPaid h m with e|b
  swap
  · exact b
  by_cases cert : ∃ c, Packets.Pattern F c
  · obtain ⟨c,w⟩ := cert
    exact Packets.guarded h.1 w
  obtain ⟨t,tail⟩ := card_eq_one.mp d
  refine Packets.Short.oneGap (x := x) (t := t)
    ⟨h,iso _ a,gapSuppliers tail,outsideEight x rfl,?_,fun _ r => realExit h m e r,
      fun c w => cert ⟨c,w⟩⟩
  intro j
  have size := small h s (h.1.2.2.1 j)
  change (F.1 j).card + 4 ≤ 9 at size
  exact (activeIntersection x (F.1 j)).trans (by omega)

def InteriorCases (F : Frame X9) (x : X9) :=
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 6)

theorem interiorGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → InteriorCases F x → Escape F x →
    (∀ c, ¬ Packets.Pattern F c) →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [shortGate]
  constructor
  · intro r F h a x m q
    apply r F h a x m
    exact q.imp id (fun ⟨t,b,c⟩ => ⟨t,b,by omega⟩)
  intro r F h a x m q e n D f d j
  by_cases b : (T F x).card = 1
  · exact oneTail h (show x ∈ isolated F by simp [m.1]) b
  apply r F h a x m _ e n D f d j
  have l := splitSize F x
  change _ = 9 at l
  exact q.imp id (fun ⟨t,v,w⟩ => ⟨t,v,by omega⟩)

theorem twoSuppliers {Y : Type} [Fintype Y] {F : Frame Y} {x t u : Y}
    (d : T F x = {t,u}) (y : Y) (a : y ∈ Packets.outside x) (b : y ≠ t) (g : y ≠ u) :
    ({x,y} : Finset Y) ∈ F.2 := by
  have h := (mem_erase.mp a).1
  by_contra n
  have q : y ∉ K F x := fun m => n (mem_filter.mp m).2.2
  have p : y ∈ T F x := mem_filter.mpr ⟨mem_univ _,h,q⟩
  rw [d,mem_insert,mem_singleton] at p
  exact p.elim b g

theorem getTwo {Y : Type} {s : Finset Y} (d : s.card = 2) :
    ∃ a b, a ≠ b ∧ s = {a,b} := card_eq_two.mp d

theorem twoTail {F : Frame X9} (h : Saturated F) {x} (a : x ∈ isolated F)
    (d : (T F x).card = 2) : (sys F h.1).Bound 4 := by
  by_cases s : Sparse F
  swap
  · exact packed h.1 s
  by_cases z : (isolated F).card = 1
  swap
  · exact evenOrMany h z
  obtain ⟨y,q⟩ := card_eq_one.mp z
  have eq : x = y := mem_singleton.mp (q ▸ a : x ∈ ({y} : Finset X9))
  subst y
  obtain ⟨i,g⟩ := exists_ne x
  have m : Single F x := ⟨q,core h a g,fun _ => coreTail h a,
    fun _ b u => avoids h b u,fun _ b _ f => bluePairs h s b f⟩
  rcases escapeOrPaid h m with e|b
  swap
  · exact b
  by_cases cert : ∃ c, Packets.Pattern F c
  · obtain ⟨c,w⟩ := cert
    exact Packets.guarded h.1 w
  obtain ⟨t,u,_,tail⟩ := getTwo d
  refine Packets.Duo.six (x := x) (t := t) (u := u)
    ⟨h,iso _ a,twoSuppliers tail,outsideEight x rfl,?_,fun _ r => realExit h m e r,
      fun c w => cert ⟨c,w⟩⟩
  intro j
  have size := small h s (h.1.2.2.1 j)
  change (F.1 j).card + 4 ≤ 9 at size
  exact (activeIntersection x (F.1 j)).trans (by omega)

/-- A single reflection suffices even if the frame has only one critical row.
The empty critical set falls under the rank-three tail theorem. -/
theorem allRings {F : Frame X9} (h : Saturated F) {x} (a : isolated F = {x})
    (g : Packets.Ring F x) : (sys F h.1).Bound 4 := by
  by_cases k : (K F x).Nonempty
  · obtain ⟨y,r⟩ := k
    exact Packets.ringCritical ⟨h,iso _ (by simp [a])⟩ g r
  by_cases s : Sparse F
  · exact rankThreeTail h s a (fewCritical h (by simp [not_nonempty_iff_eq_empty.mp k]))
  exact packed h.1 s

def MiddleCases (F : Frame X9) (x : X9) :=
    (Exact F.2 2 (fun z => z ∈ T F x) ∧ 2 ≤ (K F x).card ∧ (K F x).card ≤ 5) ∨
    (Exact F.2 1 (fun z => z ∈ T F x) ∧ 4 ≤ (K F x).card ∧ (K F x).card ≤ 5)

theorem middleGate : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F →
    ∀ x, Single F x → MiddleCases F x → Escape F x → ¬ Packets.Ring F x →
    (∀ c, ¬ Packets.Pattern F c) →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [interiorGate]
  constructor
  · intro r F h a x m q e _
    exact r F h a x m (q.imp id (fun ⟨t,b,c⟩ => ⟨t,b,by omega⟩)) e
  intro r F h a x m q e n D f d j
  by_cases b : (T F x).card = 2
  · exact twoTail h (show x ∈ isolated F by simp [m.1]) b
  by_cases g : Packets.Ring F x
  · exact allRings h m.1 g
  apply r F h a x m _ e g n D f d j
  have l := splitSize F x
  change _ = 9 at l
  exact q.imp id (fun ⟨t,v,w⟩ => ⟨t,v,by omega⟩)
end
end Relative.Saturation
