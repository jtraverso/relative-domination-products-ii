import Relative.DuoCert
import Relative.RingShift
namespace Relative.Packets.Duo
open Finset ShapeTree Saturation
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {x : X} {F : Frame X}

structure PairTail (F : Frame X) (x t u : X) : Prop where
  sat : Saturated F
  single : F.1 x = {x}
  red : ∀ y ∈ outside x, y ≠ t → y ≠ u → ({x,y} : Finset X) ∈ F.2
  size : (outside x).card = 8
  limit : ∀ i, (outside x ∩ F.1 i).card ≤ 5
  escape : ∀ y, y ≠ x → ∃ z ∈ F.1 y, ∃ w ∈ F.1 z, w ∉ F.1 y
  absent : ∀ c, ¬ Pattern F c

variable {t u : X}
variable (h : PairTail F x t u) (e : I ≃ outside x) {L H : M 8}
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
theorem missing (i j k : I) (b : cover L i j k = true) : (e k).val = t ∨ (e k).val = u := by
  by_contra! n
  apply noPair h e i j _ (h.red _ (e k).property n.1 n.2) (mem_insert_self ..)
  intro y
  rw [cover,decide_eq_true_eq] at b
  rcases b y with d|d|rfl
  · exact .inl (box.lower _ _ d)
  · exact .inr (.inl (box.lower _ _ d))
  exact .inr (.inr (mem_insert_of_mem (mem_singleton_self _)))

def Lost (e : I ≃ outside x) (t u : X) (i : I) := (e i).val = t ∨ (e i).val = u

theorem collide {i j k : I} (d : i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (a : Lost e t u i) (b : Lost e t u j) (c : Lost e t u k) : False := by
  have f {i j} (r : (e i).val = (e j).val) : i = j := e.injective (Subtype.ext r)
  rcases a with a|a <;> rcases b with b|b
  · exact d.1 (f (a.trans b.symm))
  · rcases c with c|c
    · exact d.2.1 (f (a.trans c.symm))
    exact d.2.2 (f (b.trans c.symm))
  · rcases c with c|c
    · exact d.2.2 (f (b.trans c.symm))
    exact d.2.1 (f (a.trans c.symm))
  exact d.1 (f (a.trans b.symm))

include h in
theorem fail {k : Idx} (eq : ShapeTree.entries F e = matrix k) {a : Label}
    (test : Test (matrix k) a) : ∃ i, a i = 3 ∧ Lost e t u i := by
  by_contra! n
  rw [← eq] at test
  apply h.absent _ (liftTest e _ h.single h.sat.1 _ test)
  exact fun i d => h.red _ (e i).property (fun g => n i d (.inl g)) (fun g => n i d (.inr g))

include h in
theorem last {k : Idx} (eq : ShapeTree.entries F e = matrix k) (m : Cert k) :
    k = 20 ∨ k = 27 ∨ k = 41 := by
  have box : Box F e (matrix k) (matrix k) := by
    rw [← eq]
    exact ⟨fun _ _ d => of_decide_eq_true d,fun _ _ d => decide_eq_true d⟩
  cases m with
  | last d => exact d
  | plain a m n =>
    obtain ⟨i,d,_⟩ := fail h e eq m
    exact (n i d).elim
  | forced a b i j w ma mb d z f =>
    obtain ⟨r,l,g⟩ := fail h e eq ma
    obtain ⟨s,q,v⟩ := fail h e eq mb
    exact (collide e (i := r) (j := s) (k := w) ⟨fun r' => d r l (r'.symm ▸ q),fun a => z.1 (a ▸ l),
      fun a => z.2 (a ▸ q)⟩ g v (missing h e box i j w f)).elim
  | triple a b c ma mb mc d =>
    obtain ⟨i,l,g⟩ := fail h e eq ma
    obtain ⟨j,q,v⟩ := fail h e eq mb
    obtain ⟨r,f,w⟩ := fail h e eq mc
    exact (collide e (i := i) (j := j) (k := r) ⟨fun a => ((d i).1 l).1 (a.symm ▸ q),fun a => ((d i).1 l).2 (a.symm ▸ f),
      fun a => (d j).2 q (a.symm ▸ f)⟩ g v w).elim

structure Case (F : Frame X) (x : X) (k : Idx) (a b : I) where
  h : Rim F x
  e : I ≃ outside x
  eq : ShapeTree.entries F e = matrix k
  red : ∀ i, i ≠ a → i ≠ b → ({x,(e i).val} : Finset X) ∈ F.2

include h in
theorem makeCase {k : Idx} (eq : ShapeTree.entries F e = matrix k) (a b i j r s : I)
    (d : a ≠ b) (m : cover (matrix k) i j a = true) (n : cover (matrix k) r s b = true) :
    Nonempty (Case F x k a b) := by
  have box : Box F e (matrix k) (matrix k) := by
    rw [← eq]
    exact ⟨fun _ _ z => of_decide_eq_true z,fun _ _ z => decide_eq_true z⟩
  refine ⟨⟨⟨h.sat,h.single⟩,e,eq,?_⟩⟩
  intro l q g
  have w : ¬ Lost e t u l := collide e ⟨d,Ne.symm q,Ne.symm g⟩
    (missing h e box i j a m) (missing h e box r s b n)
  exact h.red _ (e l).property (fun y => w (.inl y)) (fun y => w (.inr y))

theorem chord (p : Case F x 27 2 4) : (sys F p.h.sat.1).Bound 4 := by
  let z : I → I := Eight.v 2 4 0 1 3 5 6 7
  have q : (∀ i j, z i = z j → i = j) ∧ (∀ i j, matrix 27 (z i) (z j) = cycleMatrix true i j) ∧
      (∀ i, i = 2 ∨ i = 6 → z i ≠ 2 ∧ z i ≠ 4) := by unfold z;decide +kernel
  let f := Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ m => q.1 _ _ m,rfl⟩)
  refine Wheel.withPairs p.h (f.trans p.e) true ?_ ?_
  · funext i j
    change ShapeTree.entries F p.e (z i) (z j) = _
    rw [p.eq,q.2.1]
  exact fun i d => p.red _ (q.2.2 i d).1 (q.2.2 i d).2

def Remains (F : Frame X) (x : X) :=
  Nonempty (Case F x 20 6 7) ∨ Nonempty (Case F x 41 1 2)

include h in
theorem sound (okTable : ∀ k, Cert k) (best : ∀ f : I ≃ outside x, Score (ShapeTree.entries F f) Eight.order ≤
    Score (ShapeTree.entries F e) Eight.order)
    (tree : Node) (b : Box F e L H) (ok : Duo.check L H tree = true) : Remains F x ∨ (sys F h.sat.1).Bound 4 := by
  induction tree generalizing L H with
  | cut i j a b' ia ib =>
    rw [Duo.check,Bool.and_eq_true] at ok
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
    rw [Duo.check,decide_eq_true_eq] at ok
    let f := (Equiv.swap i j).trans e
    have a : Bound (relabel L (swap i j)) (ShapeTree.entries F f) := by
      intro s t m
      have z (k) : f k = e (swap i j k) := by simp [f,Equiv.swap_apply_def,swap]
      rw [ShapeTree.entries,decide_eq_true_eq,z,z]
      exact b.lower _ _ m
    have u : Bound (ShapeTree.entries F e) H := fun s t m => b.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono a _).trans ((best f).trans (mono u _))) ok).elim
  | better p =>
    rw [Duo.check,decide_eq_true_eq] at ok
    have inj : Function.Injective p := fun _ _ t => ok.1 _ _ t
    let g := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    have le : Bound (relabel L p) (ShapeTree.entries F (g.trans e)) :=
      fun _ _ m => decide_eq_true (b.lower _ _ m)
    have up : Bound (ShapeTree.entries F e) H := fun _ _ m => b.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono le _).trans ((best _).trans (mono up _))) ok.2).elim
  | big i a j =>
    rw [Duo.check,decide_eq_true_eq] at ok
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
    rw [Duo.check,decide_eq_true_eq] at ok
    exfalso
    apply noPair h e i j _ (h.sat.1.2.2.1 x) (h.sat.1.1 x)
    intro k
    rcases ok k with a|a
    · exact .inl (b.lower _ _ a)
    exact .inr (.inl (b.lower _ _ a))
  | three i j a l v k w z c =>
    simp only [Duo.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (collide e ok.1.1.1 (missing h e b i j a ok.1.1.2)
      (missing h e b l v k ok.1.2) (missing h e b w z c ok.2)).elim
  | closed i =>
    rw [Duo.check,decide_eq_true_eq] at ok
    have d := (mem_erase.mp (e i).property).1
    obtain ⟨z,t,w,u,n⟩ := h.escape _ d
    have q := away h d t
    obtain ⟨j,rfl⟩ := allRows e z (mem_erase.mpr ⟨q,mem_univ _⟩)
    obtain ⟨k,rfl⟩ := allRows e w (mem_erase.mpr ⟨away h q u,mem_univ _⟩)
    exact (n (b.lower _ _ (ok j (b.upper _ _ t) k (b.upper _ _ u)))).elim
  | force i j a c =>
    simp only [Duo.check,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have g := Saturation.edge h.sat _ _ (fitRow h e b i j a ok.1.2) (fitRow h e b j i c ok.2)
    exact (Bool.noConfusion (ok.1.1.symm.trans (b.upper i j g)))
  | found k =>
    have d := eqGraph e b _ (show exactBox L H (matrix k) = true from ok)
    rcases last h e d (okTable k) with rfl|rfl|rfl
    · exact .inl (.inl (makeCase h e d 6 7 7 0 6 1 (by decide) (by decide +kernel) (by decide +kernel)))
    · obtain ⟨p⟩ := makeCase h e d 2 4 6 1 7 0 (by decide) (by decide +kernel) (by decide +kernel)
      exact .inr (chord p)
    exact .inl (.inr (makeCase h e d 1 2 6 2 6 1 (by decide) (by decide +kernel) (by decide +kernel)))
  | cycle => exact .inr (ringTwoGaps h.sat h.single ⟨e,eqGraph e b _ ok⟩ t u h.red)
end
end Relative.Packets.Duo
