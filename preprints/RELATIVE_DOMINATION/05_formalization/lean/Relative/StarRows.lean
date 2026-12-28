import Relative.TwoGuard
namespace Relative.TwoPlan.Run
open Finset Saturation
open scoped Classical
noncomputable section
variable {Y : Type} {F : Frame Y} (r : Run F)

def feeds (v : r.H) i u x := r.D.J.Adj v u ∧ x ∈ r.D.A u ∧ r.c x = A i ∧
    r.over u ∧ r.tag u = i

theorem loose {v i u x} (t : r.feeds v i u x) :
    ∃ j, X j ∈ r.looseSet u := by
  obtain ⟨_,m,c,b,rfl⟩ := t
  obtain ⟨y,e,n⟩ := r.cross _ _ c
  obtain ⟨j,a,f⟩ := r.spill _ b _ m c _ e n
  rw [(r.expose _ b).1] at a
  exact ⟨_,mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,f⟩,rfl⟩⟩

theorem distinct {v i u x z} (t : r.feeds v i u x) (s : r.feeds v i u z) :
    z = x := by
  obtain ⟨_,m,c,b,rfl⟩ := t
  exact r.alone _ b _ m c _ s.2.1 s.2.2.1

theorem ticket {u j} (a : X j ∈ r.looseSet u) : X j ∈ r.Q u ∧ X j ∉ r.O u := by
  obtain ⟨f,b⟩ := mem_sdiff.mp (mem_filter.mp a).1
  exact ⟨r.incl _ f,b⟩

theorem singleLabel {v i u x} (t : r.feeds v i u x) {j} (a : X j ∈ r.looseSet u)
    (n : X (!j) ∉ r.looseSet u) :
    ∃ s ∈ F.2, (∀ y, r.c y = X j → y ∈ s) ∧
      ∀ z, r.c z = A (!i) → z ∉ F.1 x → z ∈ s := by
  obtain ⟨_,b,c,h,rfl⟩ := t
  have eq : r.looseSet u = {X j} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr a)
    rintro ⟨_|_,k⟩ p
    · have f : k = j := by_contra fun w => n (by rw [← flip w];exact p)
      subst k;exact mem_singleton_self _
    exact Bool.noConfusion (mem_filter.mp p).2
  obtain ⟨s,l⟩ := card_eq_one.mp (show (r.D.B u).card = 1 by rw [← (r.full _ h).2.2,eq];simp)
  obtain ⟨z,e,t'⟩ := r.cross _ _ c
  obtain ⟨w,m,g,_⟩ := r.otherSource _ h _ b c _ e t'
  rw [l,mem_singleton] at m
  subst w
  refine ⟨s,g,?_,?_⟩
  · intro y k
    obtain ⟨w,p,_,q⟩ := r.outside _ _ a _ k
    rw [l,mem_singleton] at p
    rwa [← p]
  intro y k q
  obtain ⟨w,p,_,r'⟩ := r.otherSource _ h _ b c _ k q
  rw [l,mem_singleton] at p
  rwa [← p]

theorem collision {v i}
    (d : exposed r.plan v i) (none : ∀ z, r.c z = A i → ¬ r.hit v z) :
    star r.plan v i := by
  have all x (c : r.c x = A i) : ∃ u, r.feeds v i u x := by
    obtain ⟨u,a,b,t,f⟩ := r.source d c (none _ c)
    exact ⟨u,a,b,c,t.1,f⟩
  have start : ∃ x, r.c x = A i := by
    obtain ⟨u,_,p⟩ := r.plan.need _ d.1 _ d.2.2.1
    obtain ⟨x,_,q⟩ := mem_image.mp (show A i ∈ r.O u from p)
    exact ⟨_,q⟩
  obtain ⟨x,e⟩ := start
  obtain ⟨u,b⟩ := all _ e
  obtain ⟨_,_,_,_,y,l,g⟩ := r.expose u b.2.2.2.1
  rw [b.2.2.2.2] at l
  obtain ⟨w,f⟩ := all _ l
  have ne : y ≠ x := by
    rintro rfl
    exact g ⟨_,inl_mem_disjSum.mpr b.2.1,r.h.1 _⟩
  by_contra fail
  have same {p q x' y' j} (s : r.feeds v i p x') (t : r.feeds v i q y')
      (a : X j ∈ r.looseSet p) (a' : X j ∈ r.looseSet q) : y' = x' := by
    by_cases h : p = q
    · subst q;exact r.distinct s t
    apply False.elim
    apply fail
    refine ⟨j,{p,q},card_pair h,?_⟩
    intro z k
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact ⟨s.1,mem_image.mpr ⟨x',s.2.1,s.2.2.1⟩,r.ticket a⟩
    exact ⟨t.1,mem_image.mpr ⟨y',t.2.1,t.2.2.1⟩,r.ticket a'⟩
  obtain ⟨j,a⟩ := r.loose b
  obtain ⟨k,a'⟩ := r.loose f
  have k' := flip (show k ≠ j from fun e' => ne (same b f a (e' ▸ a')))
  subst k
  have two z (c : r.c z = A i) : z = x ∨ z = y := by
    obtain ⟨q,t⟩ := all _ c
    obtain ⟨k,p⟩ := r.loose t
    by_cases h : k = j
    · exact .inl (same b t a (h ▸ p))
    rw [flip h] at p
    exact .inr (same f t a' p)
  obtain ⟨s,ms,hs,gs⟩ := r.singleLabel b a (fun p => ne (same b f p a'))
  obtain ⟨t,mt,ht,gt⟩ := r.singleLabel f a' (by
    rw [Bool.not_not];exact fun p => ne (same b f a p))
  obtain ⟨o,mo,ho⟩ := r.supply (A i)
  have low := r.h.2.2.2 {o,s,t} (insert_subset mo (insert_subset ms (singleton_subset_iff.mpr mt)))
    (by
      intro z _
      have p (a : z ∈ s) : ∃ k ∈ ({o,s,t} : Finset _), z ∈ k :=
        ⟨_,mem_insert_of_mem (mem_insert_self ..),a⟩
      have q (a : z ∈ t) : ∃ k ∈ ({o,s,t} : Finset _), z ∈ k :=
        ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),a⟩
      rcases c : r.c z with ⟨_|_,h⟩
      · by_cases n : h = j
        · subst h;exact p (hs _ c)
        rw [flip n] at c;exact q (ht _ c)
      by_cases n : h = i
      · subst h;exact ⟨_,mem_insert_self ..,ho _ c⟩
      rw [flip n] at c
      obtain ⟨a'',d',t'⟩ := r.cross (!i) z c
      rw [Bool.not_not] at d'
      rcases two _ d' with rfl|rfl
      · exact p (gs _ c (fun v' => t' (r.h.2.1 _ _ v')))
      exact q (gt _ c (fun v' => t' (r.h.2.1 _ _ v'))))
  exact absurd (low.trans card_le_three) (by decide)

theorem productAll (s : Scheme F) : (sys F s.h).Bound 4 := by
  intro D cov
  let t : Run F := ⟨s,D,cov⟩
  letI := D.fin
  have ok : Ready t.plan := by
    intro v i e
    by_cases z : ∃ x, t.c x = A i ∧ t.hit v x
    · exact .inl (t.partialHit e z)
    push Not at z
    exact .inr (t.collision e z)
  have b := resolve t.plan ok
  change 4 * gamma (closed D.J) D.R ≤ ∑ v, (t.S v).card at b
  simpa only [S,t,card_disjSum,sum_add_distrib,Stock.cost,Stock.count] using b
end
end Relative.TwoPlan.Run
