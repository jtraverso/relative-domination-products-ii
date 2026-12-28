import Relative.TwoTight
import Relative.StarMove
namespace Relative.TwoPlan.Run
open Finset Saturation
open scoped Classical
noncomputable section
variable {Y : Type} {F : Frame Y} (r : Run F)

def Centers := ∀ i, ∃ x, r.c x = A i ∧ ∀ y, r.c y = A i → y ∈ F.1 x

theorem source {v i} (d : exposed r.plan v i)
    {x} (a : r.c x = A i) (n : ¬ r.hit v x) :
    ∃ u, r.D.J.Adj v u ∧ x ∈ r.D.A u ∧ hard r.plan u ∧ r.tag u = i := by
  obtain ⟨u,e,t⟩ := r.vert _ d.1 _ n
  have m : A i ∈ r.O u := mem_image.mpr ⟨x,t,a⟩
  have b := d.2.2.2 u e m
  exact ⟨u,e,t,b,unique r.plan b.1 m⟩

theorem bare {v i} (d : exposed r.plan v i) (g : ∃ z, r.c z = A i ∧ r.hit v z) :
    ∃ j, r.Q v = {X j} ∧ X j ∉ r.O v ∧ (r.S v).card = 1 := by
  obtain ⟨z,h,hit⟩ := g
  have need : A i ∉ r.base v := fun t => d.2.2.1 (r.incl _ t)
  obtain ⟨u,e,m⟩ := r.plan.need v d.1 _ d.2.2.1
  have b := d.2.2.2 _ e m
  have tag : r.tag u = i := unique r.plan b.1 m
  have off k (t : k ∈ r.Q u) (n : k ∉ r.O u) : k ∉ r.Q v := by
    intro q
    exact b.2 ⟨k,t,n,v,r.D.J.symm e,d.2.1,q⟩
  have l := (r.tight u b.1).2.2
  rw [tag] at l
  have no j : A j ∉ r.Q v := by
    by_cases q : j = i
    · rw [q];exact d.2.2.1
    rw [flip q]
    exact off _ l.1 l.2.1
  have eq : r.Q v = r.base v := by
    unfold Q
    split
    next t => exact (no true (by simp [Q,t])).elim
    rfl
  have cap : (r.S v).card ≤ (r.Q v).card := by
    rw [eq]
    by_contra! a
    exact no true (by simp [Q,a])
  obtain ⟨x,t,q⟩ := mem_image.mp (show A i ∈ r.O u from m)
  obtain ⟨y,g',n⟩ := r.cross _ _ q
  rw [← tag] at g' q
  obtain ⟨k,a',l'⟩ := r.spill u b.1 x t q _ g' n
  have sub : r.Q v ⊆ {X (!k)} := by
    rintro ⟨_|_,j⟩ a
    · have l : j ≠ k := fun e' => off _ a' l' (e' ▸ a)
      rw [flip l];exact mem_singleton_self _
    exact (no _ a).elim
  obtain ⟨t',m',p'⟩ := hit
  have pos := card_pos.mpr (show (r.S v).Nonempty from ⟨_,m'⟩)
  have cost := (cap.trans (card_le_card sub)).trans_eq (card_singleton _)
  have size : (r.S v).card = 1 := by omega
  refine ⟨_,eq_of_subset_of_card_le sub ((card_singleton _).le.trans (pos.trans_le cap)),?_,size⟩
  intro o
  obtain ⟨w,s',f⟩ := mem_image.mp o
  have t'' := card_le_one.mp cost _ m' _ (show Sum.inl w ∈ r.S v from inl_mem_disjSum.mpr s')
  subst t'
  change z ∈ F.1 w at p'
  rw [(r.closedBlock _ _ f _).mp p'] at h
  simp [A,X] at h

theorem leaf {v i} (d : exposed r.plan v i) {j}
    (p : r.Q v = {X j}) (a : X j ∉ r.O v)
    (u) (e : r.D.J.Adj v u) (m : A i ∈ r.O u) :
    X (!j) ∈ r.Q u ∧ X (!j) ∉ r.O u ∧ (r.S u).card ≤ 2 := by
  have b := d.2.2.2 u e m
  have tag : r.tag u = i := unique r.plan b.1 m
  have t : X j ∈ r.base v := by
    have r' : X j ∈ r.Q v := by simp [p]
    unfold Q at r'
    split at r'
    · exact (mem_insert.mp r').resolve_left (by simp [X,A])
    exact r'
  have sk : X j ∉ r.Q u := fun w => b.2 ⟨_,w,(r.req v _ t a).2.1 u e,v,
    r.D.J.symm e,d.2.1,by change X j ∈ r.Q v; rw [p];simp⟩
  obtain ⟨x,f,q⟩ := mem_image.mp m
  obtain ⟨y,g,n⟩ := r.cross _ _ q
  rw [← tag] at g q
  obtain ⟨k,a',l'⟩ := r.spill u b.1 x f q _ g n
  have same := flip (show k ≠ j from fun u' => sk (u' ▸ a'))
  subst k
  refine ⟨a',l',?_⟩
  have sub : r.Q u ⊆ univ.erase (X j) :=
    fun _ t' => mem_erase.mpr ⟨fun h => sk (h ▸ t'),mem_univ _⟩
  have l := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ] at l
  change _ ≤ 4 - 1 at l
  have c := (r.full _ b.1).1
  omega

theorem partialHit {v i} (d : exposed r.plan v i) (g : ∃ z, r.c z = A i ∧ r.hit v z) :
    ordinary r.plan v i := by
  obtain ⟨j,p,a,s⟩ := r.bare d g
  obtain ⟨u,e,m⟩ := r.plan.need v d.1 _ d.2.2.1
  obtain ⟨l,_,n⟩ := r.leaf d p a u e m
  have b := d.2.2.2 u e m
  have tag : r.tag u = i := unique r.plan b.1 m
  have all : ∃ z, r.c z = A i ∧ ¬ r.hit v z ∧ ¬ r.hit u z := by
    by_contra! y
    let P := ((r.S v ∪ r.S u).image (row (F := F))).filter (· ∈ F.2)
    have low := r.h.2.2.2 P (fun _ t => (mem_filter.mp t).2) (by
      intro z _
      have reach (t : r.hit v z ∨ r.hit u z) : ∃ x ∈ P, z ∈ x := by
        rcases t with ⟨w,t',q⟩|⟨w,t',q⟩
        · exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_union_left _ t'),lib r.h w ⟨_,q⟩⟩,q⟩
        exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_union_right _ t'),lib r.h w ⟨_,q⟩⟩,q⟩
      apply reach
      rcases f : r.c z with ⟨_|_,k⟩
      · by_cases t : k = j
        · subst k
          have x : X j ∈ r.Q v := by simp [p]
          unfold Q at x
          have t : X j ∈ r.base v := by
            split at x
            · exact (mem_insert.mp x).resolve_left (by simp [X,A])
            exact x
          exact .inl (r.uniq _ _ t _ f)
        rw [flip t] at f
        rw [(r.expose _ b.1).1] at l
        exact .inr (r.uniq _ _ l _ f)
      by_cases t : k = i
      · subst k
        exact or_iff_not_imp_left.mpr (y z f)
      rw [flip t,← tag] at f
      have w := (r.expose _ b.1).2.2
      exact .inr ((r.req u _ w.1 w.2.1).2.2 _ f))
    have high : P.card ≤ (r.S v).card + (r.S u).card :=
      (card_filter_le ..).trans (card_image_le.trans (card_union_le ..))
    omega
  obtain ⟨z,f,o,q⟩ := all
  obtain ⟨w,t,h,_⟩ := r.source d f o
  have m' : A i ∈ r.O w := mem_image.mpr ⟨z,h,f⟩
  have ne : u ≠ w := by
    rintro rfl
    exact q ⟨_,inl_mem_disjSum.mpr h,r.h.1 _⟩
  refine ⟨j,u,w,p,a,ne,?_⟩
  intro x k
  simp only [mem_insert,mem_singleton] at k
  rcases k with rfl|rfl
  · exact ⟨e,m,l,(r.leaf d p a _ e m).2.1⟩
  exact ⟨t,m',(r.leaf d p a _ t m').1,(r.leaf d p a _ t m').2.1⟩

theorem guard (g : Centers r) : Guard r.plan := by
  intro v i d
  obtain ⟨z,h,p⟩ := g i
  have hit : r.hit v z := by
    by_contra n
    obtain ⟨u,e,m,b,f⟩ := r.source d h n
    obtain ⟨_,_,_,_,x,c,k⟩ := r.expose u b.1
    rw [f] at c
    exact k ⟨_,inl_mem_disjSum.mpr m,p _ c⟩
  exact r.partialHit d ⟨_,h,hit⟩

theorem product (s : Scheme F) (g : ∀ i, ∃ x, s.c x = A i ∧ ∀ y, s.c y = A i → y ∈ F.1 x) :
    (sys F s.h).Bound 4 := by
  intro D cov
  let t : Run F := ⟨s,D,cov⟩
  letI := D.fin
  have b := project t.plan (t.guard g)
  change 4 * gamma (closed D.J) D.R ≤ ∑ v, (t.S v).card at b
  simpa only [S,t,card_disjSum,sum_add_distrib,Stock.cost,Stock.count] using b
end
end Relative.TwoPlan.Run
