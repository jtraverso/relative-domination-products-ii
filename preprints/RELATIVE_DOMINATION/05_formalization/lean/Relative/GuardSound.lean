import Relative.GuardTree
namespace Relative.Packets
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}

structure AllCritical (F : Frame X) (x : X) : Prop where
  sat : Saturated F
  single : F.1 x = {x}
  red : ∀ y ∈ outside x, ({x,y} : Finset X) ∈ F.2
  size : (outside x).card = 8
  limit : ∀ i, (outside x ∩ F.1 i).card ≤ 4
  pair : ∀ i j, (outside x ∩ (F.1 i ∪ F.1 j)).card ≤ 6
  escape : ∀ y, y ≠ x → ∃ z ∈ F.1 y, ∃ w ∈ F.1 z, w ∉ F.1 y
  absent : ∀ c, ¬ Pattern F c

def Ring (F : Frame X) (x : X) :=
  ∃ e : I ≃ outside x, ShapeTree.entries F e = Eight.graph 0

variable (h : AllCritical F x) (e : I ≃ outside x) {L H : M 8}
variable (box : Box F e L H)

include box in
theorem eqGraph (P : M 8) (t : exactBox L H P = true) : ShapeTree.entries F e = P := by
  rw [exactBox,decide_eq_true_eq] at t
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [ShapeTree.entries,decide_eq_true_eq]
  exact ⟨fun m => (t i j).2.symm.trans (box.upper _ _ m),
    fun m => box.lower _ _ ((t i j).1.trans m)⟩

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
theorem sound (best : ∀ f : I ≃ outside x, Score (ShapeTree.entries F f) Eight.order ≤
    Score (ShapeTree.entries F e) Eight.order)
    (tree : Branch) (b : Box F e L H) (ok : Packets.verify L H tree = true) : Ring F x := by
  induction tree generalizing L H with
  | cut i j a b' ia ib =>
    rw [Packets.verify,Bool.and_eq_true] at ok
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
    rw [Packets.verify,decide_eq_true_eq] at ok
    let f := (Equiv.swap i j).trans e
    have a : Bound (relabel L (swap i j)) (ShapeTree.entries F f) := by
      intro s t m
      have z (k) : f k = e (swap i j k) := by simp [f,Equiv.swap_apply_def,swap]
      rw [ShapeTree.entries,decide_eq_true_eq,z,z]
      exact b.lower _ _ m
    have u : Bound (ShapeTree.entries F e) H := fun s t m => b.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono a _).trans ((best f).trans (mono u _))) ok).elim
  | better p =>
    rw [Packets.verify,decide_eq_true_eq] at ok
    have inj : Function.Injective p := fun _ _ t => ok.1 _ _ t
    let g := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    have le : Bound (relabel L p) (ShapeTree.entries F (g.trans e)) :=
      fun _ _ m => decide_eq_true (b.lower _ _ m)
    have up : Bound (ShapeTree.entries F e) H := fun _ _ m => b.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono le _).trans ((best _).trans (mono up _))) ok.2).elim
  | big i a j k =>
    rw [Packets.verify,decide_eq_true_eq] at ok
    have sub : outside x \ F.1 (e i).val ⊆ {(e a).val,(e j).val,(e k).val} := by
      intro y m
      obtain ⟨t,rfl⟩ := allRows e y (mem_sdiff.mp m).1
      rcases ok t with r|rfl|rfl|rfl
      · exact ((mem_sdiff.mp m).2 (b.lower _ _ r)).elim
      all_goals simp
    have u := (card_le_card sub).trans card_le_three
    have l := h.limit (e i).val
    have g := card_sdiff_add_card_inter (outside x) (F.1 (e i).val)
    rw [h.size] at g
    omega
  | pair i j k =>
    rw [Packets.verify,decide_eq_true_eq] at ok
    have sub : outside x \ (F.1 (e i).val ∪ F.1 (e j).val) ⊆ {(e k).val} := by
      intro y m
      obtain ⟨t,rfl⟩ := allRows e y (mem_sdiff.mp m).1
      rcases ok t with r|r|rfl
      · exact ((mem_sdiff.mp m).2 (mem_union_left _ (b.lower _ _ r))).elim
      · exact ((mem_sdiff.mp m).2 (mem_union_right _ (b.lower _ _ r))).elim
      exact mem_singleton_self _
    have u := card_le_card sub
    rw [card_singleton] at u
    have l := h.pair (e i).val (e j).val
    have g := card_sdiff_add_card_inter (outside x) (F.1 (e i).val ∪ F.1 (e j).val)
    rw [h.size] at g
    omega
  | closed i =>
    rw [Packets.verify,decide_eq_true_eq] at ok
    have d := (mem_erase.mp (e i).property).1
    obtain ⟨z,t,w,u,n⟩ := h.escape _ d
    have q := away h d t
    obtain ⟨j,rfl⟩ := allRows e z (mem_erase.mpr ⟨q,mem_univ _⟩)
    obtain ⟨k,rfl⟩ := allRows e w (mem_erase.mpr ⟨away h q u,mem_univ _⟩)
    exact (n (b.lower _ _ (ok j (b.upper _ _ t) k (b.upper _ _ u)))).elim
  | force i j a c =>
    simp only [Packets.verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have g := Saturation.edge h.sat _ _ (fitRow h e b i j a ok.1.2) (fitRow h e b j i c ok.2)
    exact (Bool.noConfusion (ok.1.1.symm.trans (b.upper i j g)))
  | found k =>
    have d := eqGraph e b _ (show exactBox L H (graph k) = true from ok)
    apply (h.absent (tint e (labels k.val)) ?_).elim
    apply liftTest e _ h.single h.sat.1 (fun i _ => h.red _ (e i).property)
    rw [d]
    exact nineteen k
  | cycle => exact ⟨e,eqGraph e b _ ok⟩
end
end Relative.Packets
