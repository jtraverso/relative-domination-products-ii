import Relative.Leaves
namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X}

/-- Closed blocks for the real rows on a restricted target set. -/
def ClosedBlocks (F : Frame X) (D : Finset X) (B : Finset (Finset X)) :=
  B ⊆ F.2 ∧ Covers B (fun y => y ∈ D) ∧
  (∀ s ∈ B, s ⊆ D ∧ ∀ y ∈ s, F.1 y ∩ D ⊆ s) ∧
  ∀ s ∈ B, ∀ t ∈ B, ∀ y ∈ s, y ∈ t → s = t

theorem couple (h : Valid F) {D : Finset X} (big : 2 ≤ D.card)
    (deg : ∀ y ∈ D, (F.1 y ∩ D).card ≤ 2) :
    ∃ s ⊆ D, s.card = 2 ∧ ∀ y ∈ s, F.1 y ∩ D ⊆ s := by
  by_cases e : ∃ y ∈ D, ∃ z ∈ D, z ≠ y ∧ z ∈ F.1 y
  · obtain ⟨y,m,z,n,d,t⟩ := e
    have b : ({y,z} : Finset X).card = 2 := by simp [d.symm]
    refine ⟨{y,z},insert_subset m (singleton_subset_iff.mpr n),b,?_⟩
    intro u a
    have p : ({y,z} : Finset X) ⊆ F.1 u ∩ D := by
      simp only [mem_insert,mem_singleton] at a
      rcases a with rfl|rfl
      · exact insert_subset (mem_inter.mpr ⟨h.1 _,m⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨t,n⟩))
      · exact insert_subset (mem_inter.mpr ⟨h.2.1 _ _ t,m⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h.1 _,n⟩))
    have k := deg u ((mem_inter.mp (p a)).2)
    rw [eq_of_subset_of_card_le p (by omega)]
  obtain ⟨s,p,n⟩ := exists_subset_card_eq big
  refine ⟨s,p,n,?_⟩
  intro y m z t
  by_cases d : z = y
  · exact d.symm ▸ m
  exact (e ⟨y,p m,z,(mem_inter.mp t).2,d,(mem_inter.mp t).1⟩).elim

theorem pairing (h : Valid F) (q : ℕ) (D : Finset X)
    (ok : ∀ s ⊆ D, s.card ≤ 2 → s ∈ F.2)
    (deg : ∀ y ∈ D, (F.1 y ∩ D).card ≤ 2) (size : D.card ≤ 2*q) :
    ∃ B, ClosedBlocks F D B ∧ B.card ≤ q := by
  induction q generalizing D with
  | zero =>
    have z := card_eq_zero.mp (show D.card = 0 by omega)
    subst D; exact ⟨∅,by simp [ClosedBlocks,Covers]⟩
  | succ q ih =>
    by_cases b : 2 ≤ D.card
    · obtain ⟨s,a,t,c⟩ := couple h b deg
      have sub : D \ s ⊆ D := sdiff_subset
      have len := card_sdiff_add_card_eq_card a
      obtain ⟨B,⟨l,m,n,d⟩,w⟩ := ih (D \ s) (fun u z => ok u (z.trans sub))
        (fun y k => (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
          (deg y (sub k))) (by omega)
      refine ⟨insert s B,⟨insert_subset (ok _ a t.le) l,?_,?_,?_⟩,
        (card_insert_le ..).trans (Nat.add_le_add_right w 1)⟩
      · intro y k
        by_cases f : y ∈ s
        · exact ⟨_,mem_insert_self ..,f⟩
        obtain ⟨u,v,r⟩ := m y (mem_sdiff.mpr ⟨k,f⟩)
        exact ⟨_,mem_insert_of_mem v,r⟩
      · intro u v
        rcases mem_insert.mp v with rfl|r
        · exact ⟨a,c⟩
        refine ⟨(n u r).1.trans sub,?_⟩
        intro y j z g
        have hy := mem_sdiff.mp ((n u r).1 j)
        exact (n u r).2 y j (mem_inter.mpr ⟨(mem_inter.mp g).1,
          mem_sdiff.mpr ⟨(mem_inter.mp g).2,fun f => hy.2 (c z f
            (mem_inter.mpr ⟨h.2.1 _ _ (mem_inter.mp g).1,hy.1⟩))⟩⟩)
      · intro u v u' v' y f g
        rcases mem_insert.mp v with rfl|r <;> rcases mem_insert.mp v' with rfl|r'
        · rfl
        · exact ((mem_sdiff.mp ((n _ r').1 g)).2 f).elim
        · exact ((mem_sdiff.mp ((n _ r).1 f)).2 g).elim
        exact d _ r _ r' y f g
    refine ⟨{D},⟨singleton_subset_iff.mpr (ok _ (Subset.refl _) (by omega)),
      fun y k => ⟨_,mem_singleton_self _,k⟩,?_,?_⟩,by simp⟩
    · intro u v;rw [mem_singleton.mp v];exact ⟨Subset.refl _,fun _ _ => inter_subset_right⟩
    · intro u v w t _ _ _;rw [mem_singleton.mp v,mem_singleton.mp t]

theorem blocks (h : Valid F) {D : Finset X} {B : Finset (Finset X)}
    (cl : ClosedBlocks F D B) {q : ℕ} (r : Rank F.2 q (fun y => y ∈ D))
    (size : B.card ≤ q) : (sys F h).Bound q := by
  obtain ⟨inc,cov,inside,unique⟩ := cl
  have eq := le_antisymm size (r _ inc cov)
  let patch (y : X) := if m : y ∈ D then (cov y m).choose else F.1 y
  have lib (y) : patch y ∈ F.2 := by
    unfold patch
    split
    next m => exact inc (cov y m).choose_spec.1
    exact h.2.2.1 y
  have ext (y z) (a : z ∈ D) (t : z ∈ F.1 y) : z ∈ patch y := by
    unfold patch
    split
    next m =>
      obtain ⟨v,k⟩ := (cov y m).choose_spec
      exact (inside _ v).2 y k (mem_inter.mpr ⟨t,a⟩)
    exact t
  intro W cover
  letI := W.fin
  let L (v : W.H) := (W.A v).image patch ∪ ((W.B v).filter fun a => a ∈ F.2)
  let P (v : W.H) := B.filter fun s => Covers (L v) (fun y => y ∈ s)
  have real (v) (x) (u : x ∈ W.A v) : patch x ∈ L v :=
    mem_union_left _ (mem_image_of_mem _ u)
  have paid (v) : (P v).card ≤ (W.A v).card + (W.B v).card := by
    have l := r (L v ∪ (B \ P v)) (by
      refine union_subset ?_ (sdiff_subset.trans inc)
      intro s m
      rcases mem_union.mp m with a|a
      · obtain ⟨x,_,rfl⟩ := mem_image.mp a;exact lib x
      exact (mem_filter.mp a).2) (by
        intro y m
        obtain ⟨s,t,u⟩ := cov y m
        by_cases d : s ∈ P v
        · obtain ⟨a,b,g⟩ := (mem_filter.mp d).2 y u
          exact ⟨_,mem_union_left _ b,g⟩
        exact ⟨_,mem_union_right _ (mem_sdiff.mpr ⟨t,d⟩),u⟩)
    have z := l.trans (card_union_le ..)
    have b : (B \ P v).card + (P v).card = B.card :=
      card_sdiff_add_card_eq_card (filter_subset ..)
    have c : (L v).card ≤ (W.A v).card + (W.B v).card :=
      (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
    omega
  have pc (s) (t : s ∈ B) :
      gamma (closed W.J) W.R ≤ ∑ v : W.H, if s ∈ P v then 1 else 0 := by
    rw [← sum_filter];simp only [sum_const,smul_eq_mul,mul_one]
    apply gamma_le
    intro v m
    by_cases p : s ∈ P v
    · exact ⟨_,mem_filter.mpr ⟨mem_univ _,p⟩,self _ _⟩
    have g : ¬ Covers (L v) (fun y => y ∈ s) := fun z => p (mem_filter.mpr ⟨t,z⟩)
    unfold Covers at g
    push Not at g
    obtain ⟨y,a,b⟩ := g
    have d := (inside _ t).1 a
    rcases cover v m y with ⟨i,u,k⟩|⟨i,u,k⟩|⟨w,e,j⟩
    · exact (b _ (real v i u) (ext i y d k)).elim
    · exact (b _ (mem_union_right _ (mem_filter.mpr ⟨u,k.1⟩)) k.2).elim
    have f : patch y = s := by
      rw [show patch y = (cov y d).choose from dif_pos d]
      exact unique _ (cov y d).choose_spec.1 _ t y (cov y d).choose_spec.2 a
    have hit : s ∈ L w := f ▸ real w y j
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨t,fun _ z => ⟨_,hit,z⟩⟩⟩,.inr (W.J.symm e)⟩
  have z := monoSum pc
  rw [swapSum] at z
  simp only [sum_const,smul_eq_mul,eq] at z
  change _ ≤ (∑ v, (W.A v).card) + ∑ v, (W.B v).card
  rw [← sum_add_distrib]
  refine z.trans (monoSum fun v _ => le_trans ?_ (paid v))
  rw [← sum_filter];simp only [sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun _ b => (mem_filter.mp b).2

variable [Fintype X]
theorem unitBlocks (h : Saturated F) {x} (a : x ∈ isolated F)
    {B : Finset (Finset X)} (cl : ClosedBlocks F (T F x) B) :
    ClosedBlocks F (insert x (T F x)) (insert {x} B) := by
  obtain ⟨l,m,n,d⟩ := cl
  have f : x ∉ T F x := by simp [T]
  refine ⟨insert_subset (singles h x) l,?_,?_,?_⟩
  · intro y p
    rcases mem_insert.mp p with rfl|r
    · exact ⟨_,mem_insert_self ..,mem_singleton_self _⟩
    obtain ⟨s,b,c⟩ := m _ r
    exact ⟨_,mem_insert_of_mem b,c⟩
  · intro s b
    rcases mem_insert.mp b with rfl|r
    · refine ⟨singleton_subset_iff.mpr (mem_insert_self ..),?_⟩
      intro y t
      rw [mem_singleton.mp t,iso x a]
      exact inter_subset_left
    refine ⟨(n _ r).1.trans (subset_insert ..),?_⟩
    intro y t z u
    obtain ⟨v,w⟩ := mem_inter.mp u
    rcases mem_insert.mp w with rfl|k
    · have eq := h.1.2.1 _ _ v
      rw [iso _ a,mem_singleton] at eq
      exact (f (eq ▸ (n s r).1 t)).elim
    exact (n _ r).2 _ t (mem_inter.mpr ⟨v,k⟩)
  intro s b t c y u v
  rcases mem_insert.mp b with rfl|p <;> rcases mem_insert.mp c with rfl|q
  · rfl
  · exact (f ((mem_singleton.mp u) ▸ (n _ q).1 v)).elim
  · exact (f ((mem_singleton.mp v) ▸ (n _ p).1 u)).elim
  exact d _ p _ q y u v

theorem thin (h : Saturated F) (n : Sparse F) (x : X) {s} (m : s ⊆ T F x)
    (l : s.card ≤ 2) : s ∈ F.2 := by
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with z|z|z
  · rw [card_eq_zero.mp z];exact down h (singles h x) (empty_subset _)
  · obtain ⟨y,rfl⟩ := card_eq_one.mp z;exact singles h y
  obtain ⟨y,w,_,rfl⟩ := card_eq_two.mp z
  exact bluePairs h n (m (mem_insert_self ..)) (m (mem_insert_of_mem (mem_singleton_self _)))

theorem pairable (h : Saturated F) (n : Sparse F) {x} (a : x ∈ isolated F)
    (r : Rank F.2 3 (fun y => y ∈ T F x)) (l : (T F x).card ≤ 6)
    (b : ∀ y ∈ T F x, (F.1 y ∩ T F x).card ≤ 2) : (sys F h.1).Bound 4 := by
  obtain ⟨B,u,w⟩ := pairing h.1 3 (T F x) (fun _ => thin h n x) b l
  apply blocks h.1 (unitBlocks h a u) _ ((card_insert_le ..).trans (Nat.add_le_add_right w 1))
  intro S sub cover
  obtain ⟨s,p,t⟩ := cover x (mem_insert_self ..)
  have z := r (S.erase s) ((erase_subset ..).trans sub) (by
    intro y m
    obtain ⟨v,c,d⟩ := cover y (mem_insert_of_mem m)
    refine ⟨v,mem_erase.mpr ⟨?_,c⟩,d⟩
    intro e
    exact disjoint_left.mp (avoids h (sub p) t) (e ▸ d) m)
  have g := card_erase_add_one p
  omega

theorem shortTail (h : Saturated F) (n : Sparse F) {x} (a : x ∈ isolated F)
    (r : Rank F.2 3 (fun y => y ∈ T F x)) (l : (T F x).card ≤ 5) :
    (sys F h.1).Bound 4 := by
  apply pairable h n a r (by omega)
  intro y _
  by_contra! f
  have d := card_sdiff_add_card_inter (T F x) (F.1 y)
  rw [inter_comm] at d
  have b := thin h n x (show T F x \ F.1 y ⊆ T F x from sdiff_subset) (by omega)
  have u := r {F.1 y,T F x \ F.1 y}
    (insert_subset (h.1.2.2.1 y) (singleton_subset_iff.mpr b)) (by
      intro z m
      by_cases e : z ∈ F.1 y
      · exact ⟨_,mem_insert_self ..,e⟩
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),mem_sdiff.mpr ⟨m,e⟩⟩)
  have t := u.trans (card_insert_le ..)
  simp at t
end
end Relative.Saturation
