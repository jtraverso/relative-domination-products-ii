import Relative.Absorb
import Relative.Isolates
namespace Relative.Physical
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {I : Finset X}

def Pack (L : Finset (Finset X)) (I : Finset X) :=
  ∀ a ∈ L, (a ∩ I).card ≤ 1

theorem count (sep : Pack F.2 I) {L : Finset (Finset X)} (sub : L ⊆ F.2) :
    (seen I L).card ≤ L.card := by
  have m : seen I L ⊆ L.biUnion (fun s => s ∩ I) := by
    intro x p
    obtain ⟨a,s,u,v⟩ := mem_filter.mp p
    exact mem_biUnion.mpr ⟨s,u,mem_inter.mpr ⟨v,a⟩⟩
  exact (card_le_card m).trans (card_biUnion_le.trans (by
    simpa using (monoSum (s := L) (g := fun _ => 1)
      (f := fun s => (s ∩ I).card) (fun s a => sep s (sub a)))))

theorem misses (rank : Rank F.2 (I.card+1) (fun _ => True))
    (incl : ∀ x, F.1 x ∈ F.2) {L : Finset (Finset X)} (sub : L ⊆ F.2)
    (tight : L.card ≤ (seen I L).card) :
    ∃ x, (¬ ∃ a ∈ L, x ∈ a) ∧ ∀ i ∈ I, x ∈ F.1 i → i ∈ seen I L := by
  let U := I \ seen I L
  by_contra! fail
  have h := rank (L ∪ U.image F.1) (by
    refine union_subset sub ?_
    intro s m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact incl _) (by
      intro x _
      by_cases z : ∃ a ∈ L, x ∈ a
      · obtain ⟨a,b,d⟩ := z
        exact ⟨_,mem_union_left _ b,d⟩
      obtain ⟨i,m,t,n⟩ := fail x (fun a m t => z ⟨a,m,t⟩)
      exact ⟨_,mem_union_right _ (mem_image_of_mem F.1 (show i ∈ U from
        mem_sdiff.mpr ⟨m,n⟩)),t⟩)
  have b := h.trans ((card_union_le ..).trans (Nat.add_le_add tight card_image_le))
  have e : U.card + (seen I L).card = I.card := card_sdiff_add_card_eq_card (filter_subset ..)
  omega

theorem packing (r : ∀ x, x ∈ F.1 x) (sym : ∀ x y, y ∈ F.1 x → x ∈ F.1 y)
    (incl : ∀ x, F.1 x ∈ F.2) (rank : Rank F.2 (I.card+1) (fun _ => True))
    (sep : Pack F.2 I) : (model F r).Bound (I.card+1) := by
  intro D cov
  letI := D.fin
  let L (v : D.H) := (D.A v).image F.1 ∪ ((D.B v).filter fun a => a ∈ F.2)
  let P (v : D.H) := seen I (L v)
  have real (v) (x) (u : x ∈ D.A v) : F.1 x ∈ L v :=
    mem_union_left _ (mem_image_of_mem _ u)
  have lib (v) : L v ⊆ F.2 := by
    intro s m
    rcases mem_union.mp m with t|t
    · obtain ⟨x,_,rfl⟩ := mem_image.mp t;exact incl _
    exact (mem_filter.mp t).2
  have cost (v) : (L v).card ≤ w D v :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_filter_le ..))
  have reach (v) (m : v ∈ D.R) (x) :
      (∃ s ∈ L v, x ∈ s) ∨ ∃ u, D.J.Adj v u ∧ x ∈ D.A u := by
    rcases cov v m x with ⟨y,t,p⟩|⟨z,t,p⟩|t
    · exact .inl ⟨_,real v y t,p⟩
    · exact .inl ⟨z,mem_union_right _ (mem_filter.mpr ⟨t,p.1⟩),p.2⟩
    exact .inr t
  let S := univ.filter fun v => (P v).card < w D v
  let N := D.R.filter fun v => ¬ ∃ u ∈ S, closed D.J u v
  obtain ⟨M,b,ind,dom⟩ := Binary.independent D.J N
  have tight (v) (n : v ∉ S) : w D v ≤ (P v).card :=
    Nat.le_of_not_lt fun a => n (mem_filter.mpr ⟨mem_univ _,a⟩)
  have move (v) (m : v ∈ M) :
      ∃ i ∈ P v, i ∉ D.A v ∧ ∃ u, D.J.Adj v u ∧ i ∈ P u := by
    obtain ⟨a,n⟩ := mem_filter.mp (b m)
    have z := tight v (fun f => n ⟨v,f,self _ _⟩)
    obtain ⟨x,gap,all⟩ := misses rank incl (lib v) ((cost v).trans z)
    obtain ⟨u,e,d⟩ := (reach v a x).resolve_left gap
    have le := tight u (fun f => n ⟨u,f,.inr (D.J.symm e)⟩)
    have touch : ∃ i ∈ I, i ∈ F.1 x := by
      by_contra! f
      have sm : P u ⊆ seen I ((L u).erase (F.1 x)) := by
        intro i h
        obtain ⟨t,s,j,k⟩ := mem_filter.mp h
        refine mem_filter.mpr ⟨t,s,mem_erase.mpr ⟨?_,j⟩,k⟩
        rintro rfl
        exact f i t k
      have h := (le.trans (card_le_card sm)).trans (count sep ((erase_subset ..).trans (lib u)))
      have t := card_erase_add_one (real u x d)
      have c := cost u
      omega
    obtain ⟨i,t,k⟩ := touch
    have y := sym _ _ k
    exact ⟨i,all i t y,(fun l => gap ⟨_,real v _ l,y⟩),u,e,
      mem_filter.mpr ⟨t,_,real u _ d,k⟩⟩
  let Q v := if m : v ∈ M then (P v).erase (move v m).choose else P v
  let E := S ∪ M
  have localCost (v) : (Q v).card + (if v ∈ E then 1 else 0) ≤ w D v := by
    have l := (count sep (lib v)).trans (cost v)
    by_cases m : v ∈ M
    · have t : v ∈ E := mem_union_right _ m
      simpa only [Q,dif_pos m,if_pos t,card_erase_add_one (move v m).choose_spec.1] using
        (show (P v).card ≤ w D v from l)
    simp only [Q,dif_neg m,E,mem_union,m,or_false]
    split
    next s => exact (mem_filter.mp s).2
    exact l
  let k := gamma (closed D.J) D.R
  have bonus : k ≤ E.card := by
    apply gamma_le
    intro v m
    by_cases t : ∃ u ∈ S, closed D.J u v
    · obtain ⟨u,x,y⟩ := t
      exact ⟨u,mem_union_left _ x,y⟩
    obtain ⟨u,x,y⟩ := dom v (mem_filter.mpr ⟨m,t⟩)
    exact ⟨u,mem_union_right _ x,y⟩
  have pc (x) (m : x ∈ I) : k ≤ ∑ v : D.H, if x ∈ Q v then 1 else 0 := by
    rw [← sum_filter];simp only [sum_const,smul_eq_mul,mul_one]
    apply gamma_le
    intro v t
    rcases reach v t x with p|⟨u,e,d⟩
    · have z : x ∈ P v := mem_filter.mpr ⟨m,p⟩
      by_cases a : x ∈ Q v
      · exact ⟨v,mem_filter.mpr ⟨mem_univ _,a⟩,self _ _⟩
      by_cases f : v ∈ M
      · have eq : x = (move v f).choose := by
          by_contra h
          exact a (by simpa only [Q,dif_pos f] using mem_erase.mpr ⟨h,z⟩)
        obtain ⟨u,e,w'⟩ := (move v f).choose_spec.2.2
        have n : u ∉ M := fun g => ind v f u g e
        exact ⟨u,mem_filter.mpr ⟨mem_univ _,by simpa only [Q,dif_neg n,eq] using w'⟩,
          .inr (D.J.symm e)⟩
      exact (a (by simp [Q,f,z])).elim
    · have z : x ∈ P u := mem_filter.mpr ⟨m,_,real u _ d,r x⟩
      refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,.inr (D.J.symm e)⟩
      unfold Q
      split
      next f => exact mem_erase.mpr ⟨fun e' => (move u f).choose_spec.2.1 (e' ▸ d),z⟩
      exact z
  have total : I.card*k ≤ ∑ v : D.H, (Q v).card := by
    have a := monoSum pc
    rw [swapSum] at a
    simp only [sum_const,smul_eq_mul] at a
    refine a.trans (monoSum fun v _ => ?_)
    rw [← sum_filter];simp only [sum_const,smul_eq_mul,mul_one]
    exact card_le_card fun _ b' => (mem_filter.mp b').2
  have paid := monoSum (s := univ) (fun v _ => localCost v)
  rw [sum_add_distrib,← sum_filter] at paid
  simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at paid
  change (I.card+1)*k ≤ (∑ v : D.H, (D.A v).card) + ∑ v : D.H, (D.B v).card
  rw [Nat.add_mul,one_mul,← sum_add_distrib]
  exact (Nat.add_le_add total bonus).trans paid
end
end Relative.Physical
