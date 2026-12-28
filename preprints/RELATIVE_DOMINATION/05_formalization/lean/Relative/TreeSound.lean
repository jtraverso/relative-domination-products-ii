import Relative.Interpret
namespace Relative.ShapeTree
open Finset Three Saturation
open scoped Classical
noncomputable section
variable {n : ℕ} {X : Type} [Fintype X] {F : Frame X} {x : X}
def entries (F : Frame X) {U : Finset X} (e : Fin n ≃ U) : M n :=
  fun i j => decide ((e j).val ∈ F.1 (e i).val)

variable (h : Saturated F) (sp : Sparse F) (e : Fin n ≃ T F x)

include h in
theorem eitherSupply {c d : Labels n} (a : ∀ i, c i = 0 → d i ≠ 0) :
    Has e c F 0 ∨ Has e d F 0 := by
  let S := (univ.filter (fun i => c i = 0)).image (fun i => (e i).val)
  have sub : S ⊆ T F x := by
    intro z t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact (e i).property
  by_cases m : S ∈ F.2
  · exact .inl ⟨S,m,fun i b => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,b⟩)⟩
  obtain ⟨s,p,r⟩ := alternative h sub m
  refine .inr ⟨s,p,?_⟩
  intro i k
  apply r _ (e i).property
  intro t
  obtain ⟨j,b,w⟩ := mem_image.mp t
  have eq : j = i := e.injective (Subtype.ext w)
  exact a j (mem_filter.mp b).2 (eq.symm ▸ k)

include h sp
theorem sound (r : Rank F.2 3 (fun y => y ∈ T F x)) (o : Order n)
    (best : ∀ f : Fin n ≃ T F x, Score (entries F f) o ≤ Score (entries F e) o)
    (alt : ℕ → M n → M n → Bool)
    (off : ∀ code L H, Box F e L H → alt code L H = true → Target F (T F x))
    (tree : Tree n) {L H : M n} (box : Box F e L H) (ok : verify alt o L H tree = true) :
    Target F (T F x) := by
  have pair (i j) : ({(e i).val,(e j).val} : Finset X) ∈ F.2 :=
    bluePairs h sp (e i).property (e j).property
  have no (s t : Finset X) (a : s ∈ F.2) (b : t ∈ F.2)
      (cov : ∀ z, (e z).val ∈ s ∨ (e z).val ∈ t) : False := by
    have q := r {s,t} (insert_subset a (singleton_subset_iff.mpr b)) (by
      intro y m
      obtain ⟨z,rfl⟩ := allRows e y m
      rcases cov z with u|u
      · exact ⟨_,mem_insert_self ..,u⟩
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),u⟩)
    exact absurd (q.trans card_le_two) (by decide)
  induction tree generalizing L H with
  | cut i j a b ia ib =>
    rw [verify,Bool.and_eq_true] at ok
    by_cases m : (e j).val ∈ F.1 (e i).val
    · refine ib ⟨?_,box.upper⟩ ok.2
      intro u v d
      simp only [more,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at d
      rcases d with t|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact box.lower _ _ t
      · exact m
      exact h.1.2.1 _ _ m
    refine ia ⟨box.lower,?_⟩ ok.1
    intro u v d
    have z : ¬ (edge i j u v = true) := by
      simp only [edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact m d
      exact m (h.1.2.1 _ _ d)
    simp [less,box.upper u v d,Bool.eq_false_iff.mpr z]
  | perm i j =>
    rw [verify,decide_eq_true_eq] at ok
    let f := (Equiv.swap i j).trans e
    have a : Bound (relabel L (swap i j)) (entries F f) := by
      intro s t m
      have z (k) : f k = e (swap i j k) := by simp [f,Equiv.swap_apply_def,swap]
      rw [entries,decide_eq_true_eq,z,z]
      exact box.lower _ _ m
    have b : Bound (entries F e) H := fun s t m => box.upper _ _ (of_decide_eq_true m)
    exact (Nat.not_lt_of_le ((mono a o).trans ((best f).trans (mono b o))) ok).elim
  | join i j =>
    rw [verify,decide_eq_true_eq] at ok
    exact (no _ _ (h.1.2.2.1 _) (h.1.2.2.1 _) (fun z =>
      (ok z).imp (box.lower i z) (box.lower j z))).elim
  | big i j k =>
    rw [verify,decide_eq_true_eq] at ok
    exfalso
    apply no _ _ (h.1.2.2.1 (e i).val) (pair j k)
    intro z
    rcases ok z with a|rfl|rfl
    · exact .inl (box.lower _ _ a)
    · simp
    simp
  | color c =>
    rw [verify,decide_eq_true_eq] at ok
    have p := pattern box (fun k => supply box h.1 pair (ok.1 k)) ok.2
    exact fun W => Three.bound W h.1 p r
  | focus c =>
    rw [verify,decide_eq_true_eq] at ok
    exact Focus.applyRule h.1 (centered box (fun k => supply box h.1 pair (ok.1 k)) ok) r
  | either c d =>
    rw [verify,decide_eq_true_eq] at ok
    rcases eitherSupply h e ok.2.1 with m|m
    · have s (k) : Has e c F k := by
        by_cases z : k = 0
        · exact z.symm ▸ m
        exact supply box h.1 pair (ok.1 k z).1
      exact fun W => Three.bound W h.1 (pattern box s ok.2.2.1) r
    have s (k) : Has e d F k := by
      by_cases z : k = 0
      · exact z.symm ▸ m
      exact supply box h.1 pair (ok.1 k z).2
    exact fun W => Three.bound W h.1 (pattern box s ok.2.2.2) r

  | extra code => exact off code L H box ok

theorem certify (r : Rank F.2 3 (fun y => y ∈ T F x)) (size : (T F x).card = n)
    (o : Order n) (tree : Tree n) (ok : run o Initial Any tree = true) :
    (sys F h.1).Bound 4 := by
  letI : Fintype (Fin n ≃ T F x) := Fintype.ofInjective
    (fun f : Fin n ≃ T F x => (f : Fin n → T F x)) (fun _ _ eq => Equiv.ext (congrFun eq))
  obtain ⟨f,_,b⟩ := exists_max_image univ
    (fun g : Fin n ≃ T F x => Score (entries F g) o)
    ⟨(equivFinOfCardEq size).symm,mem_univ _⟩
  refine separateTail (x := x) h (sound h sp f r o (fun g => b g (mem_univ _)) (fun _ _ _ => false) (by simp) tree ?_ ok)
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i j m
  have q : i = j := beq_iff_eq.mp m
  subst j
  exact h.1.1 _
end
end Relative.ShapeTree
