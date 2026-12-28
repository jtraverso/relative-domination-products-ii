import Relative.Minimum
namespace Relative.Stock
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type} {D : Stock X Y} {F : System X Y} {p : ℕ} (m : D.Minimal F p)
include m

theorem cut (z : D.H) (L : Finset D.H) (h : ∀ u ∈ L, closed D.J z u) :
    (D.A z).card + count L D.B < p := by
  letI := D.fin
  let U := D.R.filter fun v => ¬ closed D.J z v
  let a := fun v => if v = z then ∅ else D.A v
  let b := fun v => if v ∈ L then ∅ else D.B v
  let W : Stock X Y := ⟨D.H,D.fin,D.J,U,a,b⟩
  have c : W.Cover F := by
    intro v hv x
    obtain ⟨r,g⟩ := mem_filter.mp (show v ∈ U from hv)
    have t : v ≠ z := fun e => g (.inl e.symm)
    have l : v ∉ L := fun e => g (h v e)
    rcases m.bad.1 v r x with ⟨i,q,f⟩|⟨j,q,f⟩|⟨u,e,q⟩
    · exact .inl ⟨i,show i ∈ a v by simp [a,t,q],f⟩
    · exact .inr (.inl ⟨j,show j ∈ b v by simp [b,l,q],f⟩)
    · have n : u ≠ z := fun d => g (.inr (d ▸ D.J.symm e))
      exact .inr (.inr ⟨u,e,show x ∈ a u by simp [a,n,q]⟩)
  have ca := balance univ D.A a z (mem_univ _) (fun u e => if_neg e)
  have cb : count univ b + count L D.B = count univ D.B := by
    have f : count L D.B = ∑ u : D.H, if u ∈ L then (D.B u).card else 0 := by
      rw [← sum_filter]; simp [count]
    rw [f];unfold count;rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _; by_cases e : u ∈ L <;> simp [b,e]
  have az : (a z).card = 0 := by simp [a]
  have eq : W.cost + ((D.A z).card + count L D.B) = D.cost := by
    change count univ a + count univ b + _ = count univ D.A + count univ D.B
    omega
  have before := m.bad.2
  have pos : 0 < p := Nat.pos_of_ne_zero (by intro e; simp [e] at before)
  by_contra fail
  have lower : gamma (closed D.J) D.R ≤ gamma (closed D.J) U + 1 := by
    obtain ⟨S,e,s⟩ := gamma_realized (self D.J) U
    rw [← e]
    refine (gamma_le (D := insert z S) ?_).trans (card_insert_le ..)
    intro v r
    by_cases k : closed D.J z v
    · exact ⟨z,mem_insert_self ..,k⟩
    obtain ⟨u,hu,b'⟩ := s v (mem_filter.mpr ⟨r,k⟩)
    exact ⟨u,mem_insert_of_mem hu,b'⟩
  have step := before.trans_le (Nat.mul_le_mul_left p lower)
  rw [Nat.mul_add,Nat.mul_one] at step
  have bad : W.Bad F p := ⟨c,show W.cost < p * gamma (closed D.J) U by omega⟩
  have t := m.first W bad
  omega

theorem one (v : D.H) : (D.A v).card + (D.B v).card < p := by
  simpa [count] using cut m v {v} (by simp [self])

theorem two {v u : D.H} (e : D.J.Adj v u) :
    (D.A v).card + (D.B v).card + (D.B u).card < p := by
  have n : v ≠ u := e.ne
  have t := cut m v {v,u} (by
    intro w k; simp at k
    rcases k with rfl|rfl
    · exact self _ _
    · exact .inr e)
  simpa [count,n,Nat.add_assoc] using t

/-- Removing a real placement and retaining only its own vertical label
on a new copy of the right vertex must lose some horizontal service. -/
theorem privateReal (v : D.H) (hv : v ∈ D.R) (i : X) (hi : i ∈ D.A v) :
    ∃ x, F.f i x ∧ x ≠ i ∧ ¬ (∃ j ∈ (D.A v).erase i, F.f j x) ∧
      ¬ (∃ j ∈ D.B v, F.g j x) ∧ ¬ ∃ u, D.J.Adj v u ∧ x ∈ D.A u := by
  letI := D.fin
  by_contra no
  let q (u : Option D.H) := u.getD v
  let rel := fun u w => closed D.J (q u) (q w)
  let J := graphOf rel (fun _ _ => sym D.J _ _)
  let a := fun u => if u = v then (D.A v).erase i else D.A u
  let A : Option D.H → Finset X := fun u => Option.elim u {i} a
  let B : Option D.H → Finset Y := fun u => Option.elim u ∅ D.B
  let W : Stock X Y := ⟨Option D.H,inferInstance,J,D.R.image some,A,B⟩
  have shrink : gamma (closed D.J) D.R ≤ gamma (closed J) (D.R.image some) := by
    refine pull D.J J some q _ _ (fun x hx => mem_image_of_mem _ hx) ?_
    intro z x f
    rcases f with rfl|t
    · exact self _ _
    · exact t.2
  have cover : W.Cover F := by
    intro w hw x
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (show w ∈ D.R.image some from hw)
    have vertical (z : D.H) (e : D.J.Adj u z) (b : x ∈ D.A z) :
        ∃ t, J.Adj (some u) t ∧ x ∈ A t := by
      by_cases k : z = v ∧ x = i
      · exact ⟨none,⟨by simp,.inr (show D.J.Adj u v from k.1 ▸ e)⟩,mem_singleton.mpr k.2⟩
      refine ⟨some z,⟨by simpa using e.ne,Or.inr e⟩,show x ∈ a z from ?_⟩
      by_cases d : z = v
      · subst z; simp [a,b] at k ⊢;exact k
      · simp [a,d,b]
    change (∃ j ∈ a u, F.f j x) ∨ (∃ j ∈ D.B u, F.g j x) ∨
      ∃ t, J.Adj (some u) t ∧ x ∈ A t
    rcases m.bad.1 _ hu x with ⟨j,hj,g⟩|b|⟨z,e,b⟩
    · by_cases k : u = v ∧ j = i
      · obtain ⟨rfl,rfl⟩ := k
        by_cases t : x = j
        · exact .inr (.inr ⟨none,⟨by simp,Or.inl rfl⟩,mem_singleton.mpr t⟩)
        by_contra missing
        refine no ⟨x,g,t,fun y => missing (.inl ?_),fun y => missing (.inr (.inl y)),?_⟩
        · simpa [a] using y
        · rintro ⟨z,e,b⟩;exact missing (.inr (.inr (vertical z e b)))
      · refine .inl ⟨j,?_,g⟩
        by_cases d : u = v
        · subst u; simp [a,hj] at k ⊢;exact k
        · simp [a,d,hj]
    · exact .inr (.inl b)
    · exact .inr (.inr (vertical z e b))
  have av : (a v).card + 1 = (D.A v).card := by simp only [a,if_pos rfl];exact card_erase_add_one hi
  have bal := balance univ D.A a v (mem_univ _) (fun u e => if_neg e)
  have sizes : W.cost = D.cost := by
    change count univ A + count univ B = count univ D.A + count univ D.B
    rw [opt,opt B]
    change (#{i} + count univ a) + ((∅ : Finset Y).card + count univ D.B) = _
    rw [card_singleton,card_empty];omega
  have ext : W.exterior = D.exterior := by
    change count univ B = count univ D.B
    rw [opt]; exact Nat.zero_add _
  have bad : W.Bad F p := ⟨cover, sizes ▸ (m.bad.2.trans_le (Nat.mul_le_mul_left p shrink))⟩
  have z := m.third W bad sizes ext
  have t := balance D.R D.A a v hv (fun u e => if_neg e)
  change count D.R D.A ≤ count (D.R.image some) A at z
  unfold count at z
  rw [sum_image (show Set.InjOn (@some D.H) _ from fun _ _ _ _ e => Option.some.inj e)] at z
  change count D.R D.A ≤ count D.R a at z
  omega
end
end Relative.Stock
