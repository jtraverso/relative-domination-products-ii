import Relative.TwoBudget
namespace Relative.TwoPlan.Run
open Finset Saturation
open scoped Classical
noncomputable section
variable {Y : Type} {F : Frame Y} (r : Run F)

def over v := (r.S v).card < (r.Q v).card
def tag v := if A true ∈ r.O v then true else false

theorem flip {a b : Bool} (h : a ≠ b) : a = (!b) := by revert h;cases a <;> cases b <;> decide

theorem expose v (d : r.over v) :
    r.Q v = r.base v ∧ A (r.tag v) ∈ r.O v ∧ A (!(r.tag v)) ∈ r.base v ∧
    A (!(r.tag v)) ∉ r.O v ∧
    ∃ x, r.c x = A (r.tag v) ∧ ¬ r.hit v x := by
  have eq : r.Q v = r.base v := by
    unfold over Q at d
    unfold Q
    split
    next a =>
      rw [if_pos a] at d
      have u := card_insert_le (A true) (r.base v)
      omega
    rfl
  unfold over at d;rw [eq] at d
  have missing : ¬ ∀ k ∈ r.base v, ∀ y, r.c y = k → r.hit v y :=
    fun h => (not_lt_of_ge (r.pay _ _ h)) d
  push Not at missing
  obtain ⟨⟨_|_,i⟩,p,x,e,n⟩ := missing
  · exact (n (r.uniq _ i p x e)).elim
  change A i ∈ _ at p
  have a : A i ∈ r.O v := by_contra fun m => n ((r.req _ _ p m).2.2 x e)
  have fail : ¬ ∀ j, A j ∈ r.base v → A j ∈ r.O v :=
    fun b => (not_lt_of_ge ((r.charge v _ (Subset.refl _) b).trans (r.cost v))) d
  push Not at fail
  obtain ⟨j,q,b⟩ := fail
  have w := flip (show j ≠ i from fun l => b (l.symm ▸ a))
  subst j
  have t : r.tag v = i := by
    unfold tag;cases i
    · simp at b;simpa using b
    simp [a]
  rw [t]
  exact ⟨eq,a,q,b,x,e,n⟩

theorem full v (d : r.over v) :
    (r.Q v).card = (r.S v).card + 1 ∧ (r.O v).card = (r.D.A v).card ∧ (r.looseSet v).card = (r.D.B v).card := by
  obtain ⟨e,m,p,_,_⟩ := r.expose v d
  have l := r.charge v ((r.base v).erase (A (!(r.tag v)))) (erase_subset ..) (by
    intro i t
    have n : i = r.tag v := by_contra fun w => (mem_erase.mp t).1 (congrArg A (flip w))
    rwa [n])
  unfold over at d
  rw [e] at d ⊢
  have n := card_erase_add_one p
  have g : (r.O v).card ≤ (r.D.A v).card := card_image_le
  have h := r.tickets v
  simp only [S,card_disjSum] at d ⊢
  omega

theorem tight v (d : r.over v) :
    (r.Q v).card ≤ (r.S v).card + 1 ∧ A (r.tag v) ∈ r.O v ∧ A (!(r.tag v)) ∈ r.Q v ∧
    A (!(r.tag v)) ∉ r.O v ∧ ∃ u, r.D.J.Adj v u ∧ A (r.tag v) ∈ r.O u := by
  obtain ⟨e,m,p,t,x,l,n⟩ := r.expose _ d
  obtain ⟨u,a,b⟩ := r.vert _ (r.req _ _ p t).1 _ n
  exact ⟨(r.full _ d).1.le,m,r.incl _ p,t,u,a,mem_image.mpr ⟨x,b,l⟩⟩

def plan : Data r.H where
  J := r.D.J
  R := r.D.R
  O := r.O
  Q := r.Q
  cost v := (r.S v).card
  tag := r.tag
  real v := (r.sub v).trans (r.incl v)
  tight := r.tight
  need := by
    intro v a k n
    by_contra! h
    exact n (r.incl _ (mem_filter.mpr ⟨mem_univ _,.inr ⟨a,h⟩⟩))
  common := by
    intro v d u b j
    obtain ⟨_,_,p,n,_⟩ := r.expose _ d
    by_contra w
    exact (r.req _ _ p n).2.1 u j (flip w ▸ (r.expose _ b).2.1)

theorem alone v (d : r.over v) x (m : x ∈ r.D.A v) (e : r.c x = A (r.tag v))
    (z) (p : z ∈ r.D.A v) (g : r.c z = A (r.tag v)) : z = x := by
  exact (card_image_iff.mp (r.full _ d).2.1) p m (g.trans e.symm)

theorem otherSource v (d : r.over v) x (m : x ∈ r.D.A v) (e : r.c x = A (r.tag v))
    z (a : r.c z = A (!(r.tag v))) (n : z ∉ F.1 x) :
    ∃ s ∈ r.D.B v, s ∈ F.2 ∧ z ∈ s := by
  obtain ⟨_,_,p,q,_⟩ := r.expose v d
  obtain ⟨t,b,u⟩ := (r.req v _ p q).2.2 z a
  cases t with
  | inr s =>
    by_cases h : s ∈ F.2
    · exact ⟨_,inr_mem_disjSum.mp b,h,by simpa [row,h] using u⟩
    simp [row,h] at u
  | inl w =>
    have t := inl_mem_disjSum.mp b
    rcases f : r.c w with ⟨_|_,i⟩
    · have h := (r.closedBlock i w f z).mp u
      rw [a] at h; simp [A,X] at h
    by_cases l : i = r.tag v
    · subst i
      exact (n ((r.alone _ d _ m e w t f) ▸ (show z ∈ F.1 w from u))).elim
    rw [flip l] at f
    exact (q (mem_image.mpr ⟨_,t,f⟩)).elim

theorem spill v (d : r.over v) x (m : x ∈ r.D.A v) (e : r.c x = A (r.tag v))
    z (a : r.c z = A (!(r.tag v))) (n : z ∉ F.1 x) :
    ∃ j, X j ∈ r.Q v ∧ X j ∉ r.O v := by
  obtain ⟨s,t,_⟩ := r.otherSource v d x m e z a n
  have pos := card_pos.mpr (show (r.D.B v).Nonempty from ⟨s,t⟩)
  rw [← (r.full _ d).2.2] at pos
  obtain ⟨⟨_|_,i⟩,k⟩ := card_pos.mp pos
  · obtain ⟨u,w⟩ := mem_sdiff.mp (mem_filter.mp k).1
    exact ⟨_,r.incl _ u,w⟩
  exact Bool.noConfusion (mem_filter.mp k).2
end
end Relative.TwoPlan.Run
