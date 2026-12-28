import Relative.SevenBranch
namespace Relative.Packets.Short
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}

structure SingleTail (F : Frame X) (x t : X) : Prop where
  sat : Saturated F
  single : F.1 x = {x}
  red : ∀ y ∈ outside x, y ≠ t → ({x,y} : Finset X) ∈ F.2
  size : (outside x).card = 8
  limit : ∀ i, (outside x ∩ F.1 i).card ≤ 5
  escape : ∀ y, y ≠ x → ∃ z ∈ F.1 y, ∃ w ∈ F.1 z, w ∉ F.1 y
  absent : ∀ c, ¬ Pattern F c

variable {t : X}
variable (h : SingleTail F x t) (e : I ≃ outside x) {L H : M 8}
variable (box : Box F e L H)

include h in
theorem away {y z} (d : y ≠ x) (a : z ∈ F.1 y) : z ≠ x := by
  rintro rfl
  have q := h.sat.1.2.1 _ _ a
  rw [h.single,mem_singleton] at q
  exact d q

include h box in
theorem fitRow (i j a) (r : fits L H i j a = true) :
    insert (e j).val (F.1 (e i).val) ∈ F.2 := by
  rw [fits,Bool.and_eq_true,decide_eq_true_eq] at r
  apply down h.sat (h.sat.1.2.2.1 (e a).val)
  apply insert_subset (box.lower a j r.1)
  intro y t
  have d := away h (mem_erase.mp (e i).property).1 t
  obtain ⟨k,rfl⟩ := allRows e y (mem_erase.mpr ⟨d,mem_univ _⟩)
  exact box.lower _ _ (r.2 k (box.upper _ _ t))

include h in
theorem noPair (i j : I) (s : Finset X) (l : s ∈ F.2) (a : x ∈ s)
    (d : ∀ k, (e k).val ∈ F.1 (e i).val ∨ (e k).val ∈ F.1 (e j).val ∨ (e k).val ∈ s) :
    False := by
  have lib := h.sat.1.2.2.1
  have q := h.sat.1.2.2.2 {s,F.1 (e i).val,F.1 (e j).val}
    (insert_subset l (insert_subset (lib _) (singleton_subset_iff.mpr (lib _)))) (by
      intro y _
      by_cases n : y = x
      · exact ⟨_,mem_insert_self ..,n.symm ▸ a⟩
      obtain ⟨k,rfl⟩ := allRows e y (mem_erase.mpr ⟨n,mem_univ _⟩)
      rcases d k with f|f|f
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),f⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),f⟩
      exact ⟨_,mem_insert_self ..,f⟩)
  exact absurd (q.trans card_le_three) (by decide)

include h box in
theorem missing (i j k : I) (b : cover L i j k = true) : (e k).val = t := by
  by_contra n
  apply noPair h e i j _ (h.red _ (e k).property n) (mem_insert_self ..)
  intro y
  rw [cover,decide_eq_true_eq] at b
  rcases b y with d|d|rfl
  · exact .inl (box.lower _ _ d)
  · exact .inr (.inl (box.lower _ _ d))
  exact .inr (.inr (mem_insert_of_mem (mem_singleton_self _)))

def Tables := ∀ k : Idx, Test (matrix k) (first k.val) ∧ Test (matrix k) (second k.val) ∧
    (∀ i, first k.val i = 3 → second k.val i ≠ 3)

include h in
theorem sound (okTable : Tables) (best : ∀ f : I ≃ outside x, Score (ShapeTree.entries F f) Eight.order ≤
    Score (ShapeTree.entries F e) Eight.order)
    (tree : Node) (b : Box F e L H) (ok : Short.check L H tree = true) : Ring F x := by
  induction tree generalizing L H with
  | cut i j a b' ia ib =>
    rw [Short.check,Bool.and_eq_true] at ok
    by_cases m : (e j).val ∈ F.1 (e i).val
    · refine ib ⟨?_,b.upper⟩ ok.2
      intro u v d
      simp only [more,ShapeTree.edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at d
      rcases d with t|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact b.lower _ _ t
      · exact m
      exact h.sat.1.2.1 _ _ m
    refine ia ⟨b.lower,?_⟩ ok.1
    intro u v d
    have z : ¬ (ShapeTree.edge i j u v = true) := by
      simp only [ShapeTree.edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact m d
      exact m (h.sat.1.2.1 _ _ d)
    simp [less,b.upper u v d,Bool.eq_false_iff.mpr z]
  | swap i j =>
    rw [Short.check,decide_eq_true_eq] at ok
    let f := (Equiv.swap i j).trans e
    have a : Bound (relabel L (swap i j)) (ShapeTree.entries F f) := by
      intro s t m
      have z (k) : f k = e (swap i j k) := by simp [f,Equiv.swap_apply_def,swap]
      rw [ShapeTree.entries,decide_eq_true_eq,z,z]
      exact b.lower _ _ m
    have u : Bound (ShapeTree.entries F e) H := fun s t m => b.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono a _).trans ((best f).trans (mono u _))) ok).elim
  | better p =>
    rw [Short.check,decide_eq_true_eq] at ok
    have inj : Function.Injective p := fun _ _ t => ok.1 _ _ t
    let g := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    have le : Bound (relabel L p) (ShapeTree.entries F (g.trans e)) :=
      fun _ _ m => decide_eq_true (b.lower _ _ m)
    have up : Bound (ShapeTree.entries F e) H := fun _ _ m => b.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono le _).trans ((best _).trans (mono up _))) ok.2).elim
  | big i a j =>
    rw [Short.check,decide_eq_true_eq] at ok
    have sub : outside x \ F.1 (e i).val ⊆ {(e a).val,(e j).val} := by
      intro y m
      obtain ⟨t,rfl⟩ := allRows e y (mem_sdiff.mp m).1
      rcases ok t with r|rfl|rfl
      · exact ((mem_sdiff.mp m).2 (b.lower _ _ r)).elim
      all_goals simp
    have u := (card_le_card sub).trans card_le_two
    have l := h.limit (e i).val
    have g := card_sdiff_add_card_inter (outside x) (F.1 (e i).val)
    rw [h.size] at g
    omega
  | pair i j =>
    rw [Short.check,decide_eq_true_eq] at ok
    exfalso
    apply noPair h e i j _ (h.sat.1.2.2.1 x) (h.sat.1.1 x)
    intro k
    rcases ok k with a|a
    · exact .inl (b.lower _ _ a)
    exact .inr (.inl (b.lower _ _ a))
  | two i j a u v k =>
    simp only [Short.check,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at ok
    have d := (missing h e b i j a ok.1.2).trans (missing h e b u v k ok.2).symm
    exact (ok.1.1 (e.injective (Subtype.ext d))).elim
  | closed i =>
    rw [Short.check,decide_eq_true_eq] at ok
    have d := (mem_erase.mp (e i).property).1
    obtain ⟨z,t,w,u,n⟩ := h.escape _ d
    have q := away h d t
    obtain ⟨j,rfl⟩ := allRows e z (mem_erase.mpr ⟨q,mem_univ _⟩)
    obtain ⟨k,rfl⟩ := allRows e w (mem_erase.mpr ⟨away h q u,mem_univ _⟩)
    exact (n (b.lower _ _ (ok j (b.upper _ _ t) k (b.upper _ _ u)))).elim
  | force i j a c =>
    simp only [Short.check,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have g := Saturation.edge h.sat _ _ (fitRow h e b i j a ok.1.2) (fitRow h e b j i c ok.2)
    exact (Bool.noConfusion (ok.1.1.symm.trans (b.upper i j g)))
  | found k =>
    have d := eqGraph e b _ (show exactBox L H (matrix k) = true from ok)
    obtain ⟨l,r,z⟩ := okTable k
    rw [← d] at l r
    by_cases a : ∃ i, first k.val i = 3 ∧ (e i).val = t
    · obtain ⟨i,m,j⟩ := a
      apply (h.absent _ (liftTest e _ h.single h.sat.1 _ r)).elim
      intro w q
      apply h.red _ (e w).property
      intro eq
      have u : w = i := e.injective (Subtype.ext (eq.trans j.symm))
      exact z i m (u ▸ q)
    exact (h.absent _ (liftTest e _ h.single h.sat.1
      (fun i q => h.red _ (e i).property (fun n => a ⟨i,q,n⟩)) l)).elim
  | cycle => exact ⟨e,eqGraph e b _ ok⟩
end
end Relative.Packets.Short
