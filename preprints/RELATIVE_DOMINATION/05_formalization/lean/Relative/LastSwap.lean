import Relative.Inner
namespace Relative.LastSwap
open Finset Three Saturation Focus Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {U : Finset X} {c : X → C}

/-- Two central rows can be supplied from outside their block, but through
different colors. The first outside block has a protected second row. -/
structure Data (F : Frame X) (U : Finset X) (c : X → C) (b : X) : Prop where
  basic : Inner.Data F U c
  mark : b ∈ U ∧ c b = 1
  safe : ∀ i ∈ U, c i = 2 → b ∉ F.1 i
  gates : ∀ k : C, k ≠ 0 → ∃ z ∈ U, c z = 0 ∧
    (∀ y ∈ U, c y = 0 → y ∈ F.1 z) ∧
    (∀ i ∈ U, c i ≠ 0 → z ∈ F.1 i → c i = k ∧ i ≠ b)

variable (F U c) (W : Stock X (Finset X))
def near (v : W.H) := ∀ u, closed W.J u v → 0 ∉ base F U c W u
def offer (b : X) (v : W.H) : Finset C :=
  if 3 ≤ w W v then univ else if w W v < 2 then {0}
  else if b ∈ W.A v then {0,1} else {0,2}

variable {F U c} {b : X}
variable (h : Valid F) (p : Data F U c b) (r : Rank F.2 3 (fun y => y ∈ U))
variable (cov : ∀ v ∈ W.R, ∀ y ∈ U, Hit F W v y ∨ ∃ u, W.J.Adj v u ∧ y ∈ W.A u)

theorem lastBit : ∀ i : C, i ≠ 0 → i ≠ 1 → i = 2 := by decide

include p cov
theorem gate {v : W.H} (a : v ∈ W.R) (n : near F U c W v)
    {k : C} (q : k ≠ 0) : 0 < (W.B v).card ∨
      ∃ i ∈ W.A v, i ∉ U ∨ c i = 0 ∨ (c i = k ∧ i ≠ b) := by
  obtain ⟨z,t,_,m,g⟩ := p.gates k q
  rcases cov _ a _ t with (⟨i,j,d⟩|⟨s,j,_⟩)|⟨u,e,j⟩
  · right;refine ⟨i,j,?_⟩
    by_cases f : i ∈ U
    · right;exact or_iff_not_imp_left.mpr (fun l => g _ f l d)
    exact .inl f
  · exact .inl (card_pos.mpr ⟨s,j⟩)
  exact (n _ (.inr (W.J.symm e)) (inner W u (mem_filter.mpr
    ⟨mem_univ _,fun y t' l => .inl ⟨z,j,m y t' l⟩⟩))).elim

theorem small {v : W.H} (a : v ∈ W.R) (n : near F U c W v)
    {j} (m : j ∈ W.A v) (t : j ∈ U) (q : c j ≠ 0) : 2 ≤ w W v := by
  by_contra! l
  have pos := card_pos.mpr (show (W.A v).Nonempty from ⟨j,m⟩)
  unfold w at l
  have ar := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [card_singleton];omega)).symm
  have f (k : C) (u : k ≠ 0) : c j = k := by
    rcases gate W p cov a n u with g|⟨i,d,b'⟩
    · omega
    rw [ar,mem_singleton] at d
    subst i
    exact ((b'.resolve_left (not_not.mpr t)).resolve_left q).1
  exact absurd ((f 1 (by decide)).symm.trans (f 2 (by decide))) (by decide)

theorem supports {v : W.H} (a : v ∈ W.R) (n : near F U c W v)
    {j} (m : j ∈ W.A v) (t : j ∈ U) (q : c j = 2) : 2 ∈ offer W b v := by
  have ge := small W p cov a n m t (by rw [q];decide)
  unfold offer
  split
  · exact mem_univ _
  next low =>
    rw [if_neg (Nat.not_lt.mpr ge)]
    by_cases f : b ∈ W.A v
    · exfalso
      have ne : b ≠ j := fun e => by
        have g := p.mark.2;rw [e,q] at g;contradiction
      have sub := insert_subset f (singleton_subset_iff.mpr m)
      have two : ({b,j} : Finset X).card = 2 := by simp [ne]
      have sz := card_le_card sub
      unfold w at low
      have ar := (eq_of_subset_of_card_le sub (by omega)).symm
      rcases gate W p cov a n (show (1:C) ≠ 0 by decide) with g|⟨i,d,u⟩
      · omega
      rw [ar] at d
      rcases mem_insert.mp d with rfl|e
      · simp [p.mark.1,p.mark.2] at u
      rw [mem_singleton.mp e] at u
      simp [t,q] at u
    simp [f]

theorem pay {v : W.H} (a : v ∈ W.R) (n : near F U c W v) :
    (offer W b v).card ≤ w W v := by
  have pos : 0 < w W v := by
    unfold w
    rcases gate W p cov a n (show (1:C) ≠ 0 by decide) with g|⟨i,d,_⟩
    · omega
    have := card_pos.mpr (show (W.A v).Nonempty from ⟨i,d⟩)
    omega
  unfold offer
  split
  next l => exact (card_le_univ _).trans l
  split
  · rw [card_singleton];exact pos
  next l => split <;> exact card_le_two.trans (Nat.le_of_not_lt l)

theorem source {v : W.H} (a : v ∈ W.R) (n : near F U c W v) :
    ∃ u, W.J.Adj v u ∧ ∀ k, k ≠ 0 → k ∈ base F U c W u := by
  by_contra fail
  apply n v (self _ _)
  apply inner W
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i t z
  rcases cov _ a _ t with hit|⟨u,e,j⟩
  · exact hit
  have d := (Inner.allOther p.basic W u (n u (.inr (W.J.symm e))) j t z).2
  exact (fail ⟨u,e,fun k l => inner W u (by rw [d];exact mem_erase.mpr ⟨l,mem_univ _⟩)⟩).elim

omit cov in
theorem ordinary (v : W.H) : occ U c W v ⊆ base F U c W v := by
  intro k m
  obtain ⟨i,q,rfl⟩ := mem_image.mp m
  obtain ⟨j,u,d⟩ := mem_filter.mp q
  exact inner W _ (mem_filter.mpr ⟨mem_univ _,fun y l f =>
    .inl ⟨i,j,p.basic.complete _ u d _ l f⟩⟩)

def exposed (U : Finset X) (c : X → C) (b : X) (I : Finset W.H) (v : W.H) :=
  ∃ u ∈ I, W.J.Adj v u ∧ (∃ i ∈ W.A u, i ∈ U ∧ c i = 1) ∧ 1 ∉ offer W b u

omit cov in
theorem gap {v : W.H} (n : 0 ∉ base F U c W v) (m : 1 ∉ base F U c W v)
    (t : w W v = 0 ∨ (occ U c W v).Nonempty) : ¬ Hit F W v b := by
  have d : w W v ≤ (good F U c W v).card :=
    Nat.le_of_not_lt fun l => n (by simp [base,l])
  have ub : w W v ≤ 1 := by
    have sub : good F U c W v ⊆ ({2} : Finset C) := by
      intro i a
      have u : i ≠ 0 := fun e => n (e ▸ inner W v a)
      have j : i ≠ 1 := fun e => m (e ▸ inner W v a)
      exact mem_singleton.mpr (by exact lastBit i u j)
    exact d.trans ((card_le_card sub).trans (by simp))
  rcases t with z|⟨k,g⟩
  · unfold w at z
    have ar : W.A v = ∅ := card_eq_zero.mp (by omega)
    have br : W.B v = ∅ := card_eq_zero.mp (by omega)
    simp [Hit,ar,br]
  have z := ordinary W p v g
  obtain ⟨i,e,rfl⟩ := mem_image.mp g
  obtain ⟨a,q,u⟩ := mem_filter.mp e
  have f : c i ≠ 1 := fun l => m (l ▸ z)
  have eq : c i = 2 := lastBit _ u f
  have pos := card_pos.mpr (show (W.A v).Nonempty from ⟨i,a⟩)
  unfold w at ub
  have ar := (eq_of_subset_of_card_le (singleton_subset_iff.mpr a)
    (by rw [card_singleton];omega)).symm
  have br : W.B v = ∅ := card_eq_zero.mp (by omega)
  simp [Hit,ar,br,p.safe i q eq]

include h r in
theorem payment : 3 * gamma (closed W.J) W.R ≤ W.cost := by
  letI := W.fin
  let N := W.R.filter (near F U c W)
  obtain ⟨I,s,ind,dom⟩ := Binary.independent W.J N
  let P := base F U c W
  let changeAt (v) := exposed W U c b I v ∧ 0 < w W v ∧ ¬ (occ U c W v).Nonempty ∧ 1 ∉ P v
  let Q (v) := if v ∈ I then offer W b v else if changeAt v then {1} else P v
  have a v (m : v ∈ I) := (mem_filter.mp (s m)).1
  have n v (m : v ∈ I) := (mem_filter.mp (s m)).2
  have switched v (m : changeAt v) : 0 ∉ P v := by
    obtain ⟨u,t,e,_⟩ := m.1
    exact n u t v (.inr e)
  have fixed v (m : v ∉ I) (t : (occ U c W v).Nonempty) : Q v = P v := by
    have e : ¬ changeAt v := fun f => f.2.2.1 t
    simp [Q,m,e]
  have one v (m : v ∈ I) : 0 ∈ Q v := by
    rw [show Q v = offer W b v from if_pos m]
    unfold offer
    split_ifs <;> simp
  have paid v : (Q v).card ≤ w W v := by
    unfold Q
    split
    next i => exact pay W p cov (a v i) (n v i)
    split
    next t => rw [card_singleton];exact t.2.1
    exact Inner.charge h p.basic r W v
  have regular v i (u : i ∈ W.A v) (t : i ∈ U) (j : c i ≠ 0) (m : v ∉ I) : c i ∈ Q v := by
    have d : c i ∈ occ U c W v := mem_image_of_mem _ (mem_filter.mpr ⟨u,t,j⟩)
    rw [fixed v m ⟨_,d⟩]
    exact ordinary W p _ d
  have mark v (u : b ∈ W.A v) : 1 ∈ Q v := by
    by_cases f : v ∈ I
    · have ge := small W p cov (a v f) (n v f) u p.mark.1 (by rw [p.mark.2];decide)
      rw [show Q v = offer W b v from if_pos f]
      unfold offer
      split
      · exact mem_univ _
      simp [Nat.not_lt.mpr ge]
    exact p.mark.2 ▸ regular v b u p.mark.1 (by rw [p.mark.2];decide) f
  have all (k : C) v (m : v ∈ W.R) : ∃ u, k ∈ Q u ∧ closed W.J u v := by
    by_cases z : k = 0
    · subst k
      by_cases l : v ∈ N
      · obtain ⟨u,t,e⟩ := dom v l
        exact ⟨u,one _ t,e⟩
      have d : ¬ near F U c W v := fun t => l (mem_filter.mpr ⟨m,t⟩)
      unfold near at d
      push Not at d
      obtain ⟨u,e,g⟩ := d
      by_cases t : u ∈ I
      · exact ⟨u,one _ t,e⟩
      have f : ¬ changeAt u := fun j => switched u j g
      exact ⟨u,by simp [Q,t,f,P,g],e⟩
    by_cases t : v ∈ I
    · obtain ⟨u,e,l⟩ := source W p cov m (n v t)
      have d : u ∉ I := fun q => ind v t u q e
      have f : ¬ changeAt u := fun j => j.2.2.2 (l 1 (by decide))
      exact ⟨u,by rw [show Q u = P u by simp [Q,d,f]];exact l k z,.inr (W.J.symm e)⟩
    by_cases goodQ : k ∈ Q v
    · exact ⟨_,goodQ,self _ _⟩
    by_cases ch : changeAt v
    · obtain ⟨u,l,e,⟨i,j,g,o⟩,lost⟩ := ch.1
      have ne : k ≠ 1 := by intro h';subst k;exact goodQ (by simp [Q,t,ch])
      have f : k = 2 := lastBit k z ne
      have ge := small W p cov (a u l) (n u l) j g (by rw [o];decide)
      refine ⟨u,?_,.inr (W.J.symm e)⟩
      rw [show Q u = offer W b u from if_pos l,f]
      unfold offer at lost ⊢
      split_ifs at lost ⊢ <;> simp_all only [mem_univ,not_true_eq_false,mem_insert,
        mem_singleton,or_true]; omega
    have eQ : Q v = P v := by simp [Q,t,ch]
    have miss : k ∉ P v := by rwa [← eQ]
    have g : ∃ i ∈ U, c i = k ∧ ¬ Hit F W v i := by
      by_contra! d
      exact miss (inner W v (mem_filter.mpr ⟨mem_univ _,d⟩))
    obtain ⟨i,j,f,d⟩ := g
    obtain ⟨u,e,l⟩ := (cov v m i j).resolve_left d
    by_cases q : u ∈ I
    · by_cases keep : k ∈ offer W b u
      · exact ⟨u,by rw [show Q u = offer W b u from if_pos q];exact keep,.inr (W.J.symm e)⟩
      have k1 : k = 1 := by
        by_contra ne
        have k2 : k = 2 := lastBit k z ne
        exact keep (k2.symm ▸ supports W p cov (a u q) (n u q) l j (f.trans k2))
      rw [k1] at miss keep ⊢
      have ex : exposed W U c b I v := ⟨u,q,e,⟨i,l,j,f.trans k1⟩,keep⟩
      have alt : w W v = 0 ∨ (occ U c W v).Nonempty := by
        by_contra! no
        exact ch ⟨ex,Nat.pos_of_ne_zero no.1,by simp [no.2],miss⟩
      obtain ⟨w',eb,y⟩ := (cov v m b p.mark.1).resolve_left
        (gap W p (n u q v (.inr e)) miss alt)
      exact ⟨w',mark _ y,.inr (W.J.symm eb)⟩
    exact ⟨u,f ▸ regular _ _ l j (f.trans_ne z) q,.inr (W.J.symm e)⟩
  have cost := (countPalettes W.R Q all).trans (monoSum fun v _ => paid v)
  unfold w at cost
  rw [sum_add_distrib] at cost
  exact cost
end
end Relative.LastSwap
