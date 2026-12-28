import Relative.DoubleStar
namespace Relative.TwoPlan
open Finset
open scoped Classical
noncomputable section
abbrev C := Bool × Bool
def A (i : Bool) : C := (true,i)
def X (i : Bool) : C := (false,i)
variable {H : Type} [Fintype H]
structure Data (H : Type) where
  J : SimpleGraph H
  R : Finset H
  O : H → Finset C
  Q : H → Finset C
  cost : H → ℕ
  tag : H → Bool
  real : ∀ v, O v ⊆ Q v
  need : ∀ v ∈ R, ∀ c, c ∉ Q v → ∃ u, J.Adj v u ∧ c ∈ O u
  tight : ∀ v, cost v < (Q v).card →
    (Q v).card ≤ cost v + 1 ∧ A (tag v) ∈ O v ∧ A (!(tag v)) ∈ Q v ∧
    A (!(tag v)) ∉ O v ∧ (∃ u, J.Adj v u ∧ A (tag v) ∈ O u)
  common : ∀ v, cost v < (Q v).card → ∀ u, cost u < (Q u).card → J.Adj v u → tag u = tag v

variable (p : Data H)
def bad (v) := p.cost v < (p.Q v).card
def trade (v) (c) := c ∈ p.Q v ∧ c ∉ p.O v ∧
    ∃ w, p.J.Adj v w ∧ ¬ bad p w ∧ c ∈ p.Q w
def hard (v) := bad p v ∧ ¬ ∃ c, trade p v c

def exposed (v) (i) := v ∈ p.R ∧ ¬ bad p v ∧ A i ∉ p.Q v ∧
  ∀ u, p.J.Adj v u → A i ∈ p.O u → hard p u

def Guard := ∀ v i, exposed p v i →
  ∃ j u w, p.Q v = {X j} ∧ X j ∉ p.O v ∧ u ≠ w ∧
    ∀ z ∈ ({u,w} : Finset H), p.J.Adj v z ∧ A i ∈ p.O z ∧
      X (!j) ∈ p.Q z ∧ X (!j) ∉ p.O z

omit [Fintype H] in
theorem unique (p : Data H) {v} (d : bad p v) {i} (m : A i ∈ p.O v) : p.tag v = i := by
  have t := (p.tight v d).2.2.2.1
  by_contra q
  have e : (!(p.tag v)) = i := by revert q;cases p.tag v <;> cases i <;> decide
  exact t (e.symm ▸ m)

theorem project (g : Guard p) :
    4 * gamma (closed p.J) p.R ≤ ∑ v, p.cost v := by
  let S := univ.filter (hard p)
  obtain ⟨I,sub,ind,dom⟩ := Binary.independent p.J S
  have hi v (a : v ∈ I) := (mem_filter.mp (sub a)).2
  have outside v (a : ¬ bad p v) : v ∉ I := fun m => a (hi _ m).1
  have move v (a : bad p v ∧ v ∉ I) :
      ∃ k ∈ p.Q v, k ∉ p.O v ∧ (trade p v k ∨
      (k = A (!(p.tag v)) ∧ ∃ u ∈ I, p.J.Adj v u ∧ k ∈ p.Q u)) := by
    by_cases t : ∃ k, trade p v k
    · obtain ⟨k,d⟩ := t
      exact ⟨_,d.1,d.2.1,.inl d⟩
    obtain ⟨u,m,r⟩ := dom v (mem_filter.mpr ⟨mem_univ _,a.1,t⟩)
    have j := p.J.symm (r.resolve_left (fun f => a.2 (f ▸ m)))
    have b := (hi _ m).1
    have e := p.common _ a.1 _ b j
    have l := (p.tight v a.1).2.2
    exact ⟨_,l.1,l.2.1,.inr ⟨rfl,u,m,j,by rw [← e];exact (p.tight u b).2.2.1⟩⟩
  let drop v := if a : bad p v ∧ v ∉ I then (move v a).choose else A (p.tag v)
  let P v := if bad p v then (p.Q v).erase (drop v) else p.Q v
  have fixed v (a : ¬ bad p v) : P v = p.Q v := if_neg a
  have rem v (m : v ∈ I) : P v = (p.Q v).erase (A (p.tag v)) := by
    simp [P,drop,(hi _ m).1,m]
  have kept v (n : v ∉ I) k (m : k ∈ p.O v) : k ∈ P v := by
    by_cases d : bad p v
    · have a := And.intro d n
      simp only [P,if_pos d,drop,dif_pos a]
      exact mem_erase.mpr ⟨fun e => (move v a).choose_spec.2.1 (e ▸ m),p.real _ m⟩
    rw [fixed v d];exact p.real _ m
  have paid v : (P v).card ≤ p.cost v := by
    unfold P
    split
    next d =>
      have t := p.tight _ d
      have a : drop v ∈ p.Q v := by
        unfold drop
        split
        next b => exact (move v b).choose_spec.1
        exact p.real _ t.2.1
      have u := card_erase_add_one a
      omega
    next d => exact le_of_not_gt d
  let miss v i := v ∈ p.R ∧ ¬ bad p v ∧ A i ∉ P v ∧
    ∀ u, p.J.Adj v u → A i ∉ P u
  have data v i (d : miss v i) :
      ∃ j u w, p.Q v = {X j} ∧ X j ∉ p.O v ∧ u ≠ w ∧
        ∀ z ∈ ({u,w} : Finset H), p.J.Adj v z ∧ z ∈ I ∧ p.tag z = i ∧
          X (!j) ∈ p.Q z ∧ X (!j) ∉ p.O z := by
    have lost u (a : p.J.Adj v u) (t : A i ∈ p.O u) : u ∈ I := by
      by_contra n
      exact d.2.2.2 _ a (kept _ n _ t)
    obtain ⟨j,u,w,q,t,l,e⟩ := g v i ⟨d.1,d.2.1,by rw [← fixed _ d.2.1];exact d.2.2.1,
      fun _ a b => hi _ (lost _ a b)⟩
    refine ⟨j,u,w,q,t,l,?_⟩
    intro z b
    obtain ⟨r,m,f⟩ := e z b
    have n := lost _ r m
    exact ⟨r,n,unique p (hi _ n).1 m,f⟩
  let B := univ.filter (fun v => ∃ i, miss v i)
  have param v : ∃ i j u w, v ∈ B → miss v i ∧ p.Q v = {X j} ∧ X j ∉ p.O v ∧ u ≠ w ∧
        ∀ z ∈ ({u,w} : Finset H), p.J.Adj v z ∧ z ∈ I ∧ p.tag z = i ∧
          X (!j) ∈ p.Q z ∧ X (!j) ∉ p.O z := by
    by_cases b : v ∈ B
    · obtain ⟨i,d⟩ := (mem_filter.mp b).2
      obtain ⟨j,u,w,f⟩ := data _ _ d
      exact ⟨i,j,u,w,fun _ => ⟨d,f⟩⟩
    exact ⟨false,false,v,v,fun a => (b a).elim⟩
  choose i j l r ok using param
  have safe u (t : u ∈ I) : u ∉ B := fun a => (ok u a).1.2.1 (hi _ t).1
  have step v (a : v ∈ B) u (t : u ∈ ({l v,r v} : Finset H)) := (ok _ a).2.2.2.2 u t
  have visible v (a : v ∈ B) :
      A (!(i v)) ∈ P (l v) ∧ p.J.Adj v (l v) := by
    obtain ⟨d,t,f,_⟩ := step _ a _ (mem_insert_self ..)
    rw [rem _ t,← f]
    exact ⟨mem_erase.mpr ⟨by simp [A],(p.tight _ (hi _ t).1).2.2.1⟩,d⟩
  have realSafe u k (m : k ∈ p.O u) (q : k ∈ P u) :
      k ∈ P u ∧ (u ∈ B → k ≠ X (j u)) ∧
      ∀ w ∈ B, u ∈ ({l w,r w} : Finset H) → k ≠ X (!(j w)) :=
    ⟨q,fun a e => (ok _ a).2.2.1 (e ▸ m),fun w a t e => (step w a _ t).2.2.2.2 (e ▸ m)⟩
  have aux : Nonempty (DoubleStar.Exchange p.J p.R P) := by
    refine ⟨⟨B,fun v => X (j v),fun v => X (!(j v)),fun v => A (i v),l,r,
      fun v a => ⟨(step _ a _ (mem_insert_self ..)).1,
        (step _ a _ (by simp)).1,(ok _ a).2.2.2.1⟩,?_,?_,?_,?_⟩⟩
    · intro v a
      rw [fixed _ (ok _ a).1.2.1,(ok _ a).2.1];simp
    · intro v a u t
      obtain ⟨_,m,_,f,_⟩ := step v a u t
      rw [rem _ m]
      exact ⟨safe _ m,mem_erase.mpr ⟨by simp [A,X],f⟩⟩
    · intro v a w b u t d
      obtain ⟨adj,m,e,_,_⟩ := step v a u t
      obtain ⟨_,_,f,h,n⟩ := step w b u d
      refine ⟨?_,congrArg A (f.symm.trans e)⟩
      by_contra q
      have c : (!(j w)) = j v := by
        simp only [X,Prod.mk.injEq,true_and] at q
        revert q;cases j w <;> cases j v <;> decide
      apply (hi _ m).2
      refine ⟨_,h,n,v,p.J.symm adj,(ok _ a).1.2.1,?_⟩
      rw [(ok _ a).2.1,c];simp
    · intro v a k n
      by_cases localP : k ∈ P v
      · exact .inl localP
      right
      have active u (_t : p.J.Adj v u) (d : k ∈ P u) (c : ∃ b, k = A b) :
          k ∈ P u ∧ (u ∈ B → k ≠ X (j u)) ∧
          ∀ w ∈ B, u ∈ ({l w,r w} : Finset H) → k ≠ X (!(j w)) := by
        obtain ⟨b,rfl⟩ := c
        exact ⟨d,by simp [A,X]⟩
      by_cases q : k ∈ p.Q v
      · have b : bad p v := by
          by_contra y
          rw [fixed _ y] at localP;contradiction
        by_cases z : v ∈ I
        · rw [rem _ z] at localP
          have e : k = A (p.tag v) := by_contra fun m => localP (mem_erase.mpr ⟨m,q⟩)
          obtain ⟨u,d,t⟩ := (p.tight v b).2.2.2.2
          rw [← e] at t
          exact ⟨u,d,realSafe u k t (kept u (fun m => ind _ z _ m d) _ t)⟩
        have w := And.intro b z
        have e : k = (move v w).choose := by
          by_contra l'
          apply localP
          simp only [P,if_pos b,drop,dif_pos w]
          exact mem_erase.mpr ⟨l',q⟩
        have h := (move v w).choose_spec.2.2
        rw [← e] at h
        rcases h with ⟨_,_,u,t,y,h⟩|⟨f,u,z',d,t⟩
        · refine ⟨u,t,by rwa [fixed _ y],?_,fun w' a' m => (outside u y (step _ a' _ m).2.1).elim⟩
          intro d f
          have neq : A (i u) ≠ k := by rw [f];simp [A,X]
          have g' : A (i u) ∈ p.Q v := by
            have s := p.tight _ b
            have alt : i u = p.tag v ∨ i u = !(p.tag v) := by
              generalize i u = c; generalize p.tag v = b';cases c <;> cases b' <;> decide
            rcases alt with o|o
            · rw [o];exact p.real _ s.2.1
            rw [o];exact s.2.2.1
          apply (ok u d).1.2.2.2 v (p.J.symm t)
          simp only [P,if_pos b,drop,dif_pos w,← e]
          exact mem_erase.mpr ⟨neq,g'⟩
        · refine ⟨u,d,active u d ?_ ⟨_,f⟩⟩
          rw [rem _ z',p.common v b u (hi _ z').1 d]
          exact mem_erase.mpr ⟨by rw [f];simp [A],t⟩
      obtain ⟨u,d,t⟩ := p.need _ a _ q
      by_cases u' : k ∈ P u
      · exact ⟨u,d,realSafe _ _ t u'⟩
      have m : u ∈ I := by_contra fun h => u' (kept _ h _ t)
      rw [rem _ m] at u'
      have e : k = A (p.tag u) := by_contra fun h => u' (mem_erase.mpr ⟨h,p.real _ t⟩)
      by_cases z : ∃ w, p.J.Adj v w ∧ k ∈ P w
      · obtain ⟨w,j',h⟩ := z
        exact ⟨w,j',active _ j' h ⟨_,e⟩⟩
      have y : ¬ bad p v := by
        intro b
        rw [e,p.common _ b _ (hi _ m).1 d] at q
        exact q (p.real _ (p.tight _ b).2.1)
      have b : v ∈ B := mem_filter.mpr ⟨mem_univ _,p.tag u,a,y,e ▸ localP,
        fun w h t' => z ⟨w,h,e.symm ▸ t'⟩⟩
      have neq : p.tag u ≠ i v := fun r' => n b (by rw [e,r'])
      have eq : p.tag u = !(i v) := by
        revert neq;cases p.tag u <;> cases i v <;> decide
      exact (z ⟨_,(visible v b).2,by rw [e,eq];exact (visible v b).1⟩).elim
  obtain ⟨E⟩ := aux
  exact (DoubleStar.repair E).trans (monoSum fun v _ => paid v)
end
end Relative.TwoPlan
