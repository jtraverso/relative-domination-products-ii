import Relative.TwoPlan
namespace Relative.TwoPlan
open Finset
open scoped Classical
noncomputable section
variable {H : Type} (p : Data H)

def ordinary (v : H) (i : Bool) :=
  ∃ j u w, p.Q v = {X j} ∧ X j ∉ p.O v ∧ u ≠ w ∧
    ∀ z ∈ ({u,w} : Finset H), p.J.Adj v z ∧ A i ∈ p.O z ∧
      X (!j) ∈ p.Q z ∧ X (!j) ∉ p.O z

def star (v : H) (i : Bool) :=
  ∃ j, ∃ L : Finset H, L.card = 2 ∧ ∀ u ∈ L, p.J.Adj v u ∧ A i ∈ p.O u ∧
    X j ∈ p.Q u ∧ X j ∉ p.O u

def Ready := ∀ v i, exposed p v i → ordinary p v i ∨ star p v i
variable [Fintype H]
def overflow := univ.filter (bad p)

/-- Moving two obligations to the center costs two slots. Each leaf
retains every real color and releases one unit of its original budget. -/
theorem descend (ok : Ready p) {v i} (m : exposed p v i) (s : star p v i) :
    ∃ q : Data H, q.J = p.J ∧ q.R = p.R ∧ Ready q ∧
      (∑ u, q.cost u) ≤ ∑ u, p.cost u ∧ (overflow q).card < (overflow p).card := by
  obtain ⟨j,L,n,g⟩ := s
  let B := ({A (!i),X j} : Finset C)
  have size : B.card = 2 := card_pair (by simp [A,X])
  have z : v ∉ L := fun t => p.J.loopless _ (g _ t).1
  have info u (l : u ∈ L) : bad p u ∧ B ⊆ p.Q u ∧ Disjoint B (p.O u) := by
    obtain ⟨a,b,c,d⟩ := g _ l
    have h := (m.2.2.2 _ a b).1
    have t := (p.tight _ h).2.2
    rw [unique p h b] at t
    exact ⟨h,insert_subset t.1 (singleton_subset_iff.mpr c),disjoint_left.mpr (by
      intro k w e
      simp only [B,mem_insert,mem_singleton] at w
      rcases w with rfl|rfl
      · exact t.2.1 e
      exact d e)⟩
  let Q u := if u = v then p.Q u ∪ B else if u ∈ L then p.Q u \ B else p.Q u
  let O u := if u = v then p.O u ∪ B else p.O u
  let w u := if u = v then p.cost u + 2 else if u ∈ L then (Q u).card else p.cost u
  have big u : p.O u ⊆ O u := by
    unfold O;split
    · exact subset_union_left
    exact Subset.rfl
  have real u : O u ⊆ Q u := by
    unfold O Q
    split
    · exact union_subset_union (p.real _) Subset.rfl
    split
    next a =>
      intro k b
      exact mem_sdiff.mpr ⟨p.real _ b,fun d => disjoint_left.mp (info u a).2.2 d b⟩
    exact p.real _
  have still u (a : w u < (Q u).card) :
      bad p u ∧ Q u = p.Q u ∧ O u = p.O u ∧ w u = p.cost u := by
    by_cases b : u = v
    · subst u
      have f := card_union_le (p.Q v) B
      have r := le_of_not_gt m.2.1
      change (p.Q v).card ≤ p.cost v at r
      simp only [w,Q,if_true] at a
      omega
    by_cases d : u ∈ L
    · simp [w,b,d] at a
    simp only [w,Q,if_neg b,if_neg d] at a
    exact ⟨a,by simp [Q,b,d],by simp [O,b],by simp [w,b,d]⟩
  let q : Data H := {
    J := p.J, R := p.R, O := O, Q := Q, cost := w, tag := p.tag
    real := real
    need := by
      intro u t k h
      by_cases d : k ∈ p.Q u
      · by_cases l : u ∈ L
        · have a : u ≠ v := fun e => z (e ▸ l)
          have c : k ∈ B := by_contra fun f => h (by
            simp only [Q,if_neg a,if_pos l];exact mem_sdiff.mpr ⟨d,f⟩)
          exact ⟨v,p.J.symm (g _ l).1,by simp [O,c]⟩
        exact (h (by unfold Q;split;exact mem_union_left _ d;simpa [l])).elim
      obtain ⟨t',e,b⟩ := p.need u t k d
      exact ⟨_,e,big _ b⟩
    tight := by
      intro u h
      obtain ⟨d,a,b,c⟩ := still u h
      obtain ⟨t,f,r,k,o,e,y⟩ := p.tight _ d
      rw [a,b,c]
      exact ⟨t,f,r,k,o,e,big _ y⟩
    common := fun u a t b => p.common u (still _ a).1 t (still _ b).1 }
  have lower u (h : hard q u) : hard p u ∧ q.Q u = p.Q u ∧ q.O u = p.O u := by
    obtain ⟨d,a,b,_⟩ := still u h.1
    refine ⟨⟨d,?_⟩,a,b⟩
    rintro ⟨k,f,o,t,e,r,l⟩
    have lt : t ∉ L := fun j' => r (info _ j').1
    apply h.2
    refine ⟨k,by change k ∈ Q u;rwa [a],by change k ∉ O u;rwa [b],
      t,e,fun c => r (still _ c).1,?_⟩
    change k ∈ Q t
    unfold Q
    split
    · exact mem_union_left _ l
    simpa [lt]
  have intact u k (a : exposed q u k) :
      exposed p u k ∧ q.Q u = p.Q u ∧ q.O u = p.O u := by
    have y : u ∉ L := by
      intro t
      have l := g u t
      have ok' : A i ∈ q.Q u := real _ (big _ l.2.1)
      have neq : k ≠ i := fun f => a.2.2.1 (f.symm ▸ ok')
      have eq : k = (!i) := by revert neq;cases k <;> cases i <;> decide
      have f := a.2.2.2 v (p.J.symm l.1) (by change A k ∈ O v;simp [O,B,eq])
      exact m.2.1 (lower v f).1.1
    have f : u ≠ v := by
      rintro rfl
      have neq : k ≠ (!i) := fun h => a.2.2.1 (by change A k ∈ Q u;simp [Q,B,h])
      have eq : k = i := by revert neq;cases k <;> cases i <;> decide
      obtain ⟨t,b⟩ := card_pos.mp (show 0 < L.card by omega)
      have d := g t b
      have r := (a.2.2.2 t d.1 (big _ (eq.symm ▸ d.2.1))).1
      have t' : t ≠ u := fun e => z (e ▸ b)
      change w t < (Q t).card at r
      simp [w,t',b] at r
    have e : q.Q u = p.Q u := by change Q u = _;simp [Q,f,y]
    have w' : q.cost u = p.cost u := by change w u = _;simp [w,f,y]
    refine ⟨⟨a.1,?_,by rw [← e];exact a.2.2.1,fun t j' t' =>
      (lower t (a.2.2.2 t j' (big _ t'))).1⟩,e,by change O u = _;simp [O,f]⟩
    intro b
    apply a.2.1
    unfold bad;rw [w',e];exact b
  refine ⟨q,rfl,rfl,?_,?_,?_⟩
  · intro u k a
    obtain ⟨e,t,d⟩ := intact u k a
    have safe x (b : p.J.Adj u x) (h : A k ∈ p.O x) :=
      lower _ (a.2.2.2 x b (big _ h))
    rcases ok _ _ e with ⟨j',l,r,h,f,b,y⟩|⟨j',T,h,y⟩
    · left
      refine ⟨j',l,r,t.trans h,by rwa [d],b,?_⟩
      intro x l'
      obtain ⟨b',g',z',p'⟩ := y _ l'
      obtain ⟨_,a',o'⟩ := safe _ b' g'
      exact ⟨b',big _ g',by rwa [a'],by rwa [o']⟩
    right
    refine ⟨j',T,h,?_⟩
    intro x l'
    obtain ⟨b',g',z',p'⟩ := y _ l'
    obtain ⟨_,a',o'⟩ := safe _ b' g'
    exact ⟨b',big _ g',by rwa [a'],by rwa [o']⟩
  · have point u : q.cost u + (if u ∈ L then 1 else 0) ≤ p.cost u + (if u = v then 2 else 0) := by
      change w u + _ ≤ _
      by_cases f : u = v
      · subst u;simp [w,z]
      by_cases l : u ∈ L
      · obtain ⟨d,a,_⟩ := info _ l
        have r := card_sdiff_add_card_eq_card a
        have t := (p.tight u d).1
        simp only [w,Q,if_neg f,if_pos l];omega
      simp [w,f,l]
    have total := monoSum (s := univ) (fun u _ => point u)
    rw [sum_add_distrib,sum_add_distrib] at total
    have x : (∑ u, if u ∈ L then 1 else 0 : ℕ) = 2 := by rw [← sum_filter];simp [n]
    rw [x] at total
    have c : (∑ u : H, if u = v then 2 else 0 : ℕ) = 2 := by
      rw [← sum_filter,show univ.filter (fun u => u = v) = {v} by ext;simp];simp
    rw [c] at total;omega
  apply card_lt_card
  refine ⟨fun u t => mem_filter.mpr ⟨mem_univ _,(still _ (mem_filter.mp t).2).1⟩,?_⟩
  intro sub
  obtain ⟨u,a⟩ := card_pos.mp (show 0 < L.card by omega)
  have r := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ u,(info _ a).1⟩))).2
  have f : u ≠ v := fun e => z (e ▸ a)
  change w u < (Q u).card at r
  simp [w,f,a] at r

theorem resolve (p : Data H) (ok : Ready p) : 4 * gamma (closed p.J) p.R ≤ ∑ v, p.cost v := by
  by_cases g : Guard p
  · exact project p g
  obtain ⟨v,i,a,b⟩ := show ∃ v i, exposed p v i ∧ ¬ ordinary p v i from by
    by_contra! t
    exact g t
  obtain ⟨q,j,r,t,w,n⟩ := descend p ok a ((ok _ _ a).resolve_left b)
  have u := resolve q t
  rw [j,r] at u
  exact u.trans w
termination_by (overflow p).card
end
end Relative.TwoPlan
