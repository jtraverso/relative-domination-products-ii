import Relative.Local
namespace Relative.Stock
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type} {D : Stock X Y} {F : System X Y} {p : ℕ} (m : D.Minimal F p)
include m

theorem replace (v : D.H) (L : Finset Y) (sub : L ⊆ D.B v)
    (pos : L.Nonempty) (K : Finset X) (small : K.card ≤ L.card) :
    v ∈ D.R ∧ ∃ x, (∃ j ∈ L, F.g j x) ∧ ¬ (∃ i ∈ D.A v ∪ K, F.f i x) ∧
      ¬ (∃ j ∈ D.B v \ L, F.g j x) ∧ ¬ ∃ u, D.J.Adj v u ∧ x ∈ D.A u := by
  letI := D.fin
  by_contra missing
  let a := fun u => if u = v then D.A v ∪ K else D.A u
  let b := fun u => if u = v then D.B v \ L else D.B u
  let W : Stock X Y := ⟨D.H,D.fin,D.J,D.R,a,b⟩
  have keep (u) : D.A u ⊆ a u := by
    by_cases h : u = v
    · subst u;simp [a]
    · simp [a,h]
  have cov : W.Cover F := by
    intro u hu x
    change (∃ j ∈ a u, F.f j x) ∨ (∃ j ∈ b u, F.g j x) ∨ ∃ z, D.J.Adj u z ∧ x ∈ a z
    rcases m.bad.1 u hu x with ⟨j,hj,t⟩|⟨j,hj,t⟩|⟨z,e,k⟩
    · exact .inl ⟨j,keep _ hj,t⟩
    · by_cases h : u = v
      · subst u
        by_cases g : j ∈ L
        · by_contra n
          refine missing ⟨hu,x,⟨j,g,t⟩,fun f => n (.inl ?_),fun f => n (.inr (.inl ?_)),?_⟩
          · simpa [a] using f
          · simpa [b] using f
          · rintro ⟨z,e,k⟩;exact n (.inr (.inr ⟨z,e,keep _ k⟩))
        · exact .inr (.inl ⟨j,by simp [b,hj,g],t⟩)
      · exact .inr (.inl ⟨j,by simp [b,h,hj],t⟩)
    · exact .inr (.inr ⟨z,e,keep _ k⟩)
  have ea := balance univ D.A a v (mem_univ _) (fun u e => if_neg e)
  have eb := balance univ D.B b v (mem_univ _) (fun u e => if_neg e)
  have pay : (a v).card ≤ (D.A v).card + K.card := by simp only [a,if_pos rfl];exact card_union_le ..
  have cut : (b v).card + L.card = (D.B v).card := by
    simp only [b,if_pos rfl]; exact card_sdiff_add_card_eq_card sub
  have le : W.cost ≤ D.cost := by
    change count univ a + count univ b ≤ count univ D.A + count univ D.B
    omega
  have bad : W.Bad F p := ⟨cov,le.trans_lt m.bad.2⟩
  have t := m.second W bad (Nat.le_antisymm le (m.first W bad))
  change count univ D.B ≤ count univ b at t
  have l := card_pos.mpr pos
  omega

theorem useful (v u : D.H) (r : v ∈ D.R) (s : u ∈ D.R) (e : D.J.Adj v u) :
    (∃ x ∈ D.A u, ¬ (∃ i ∈ D.A v, F.f i x) ∧ ¬ ∃ j ∈ D.B v, F.g j x) ∨
    (∃ x ∈ D.A v, ¬ (∃ i ∈ D.A u, F.f i x) ∧ ¬ ∃ j ∈ D.B u, F.g j x) := by
  by_contra n
  let E := fun x y => D.J.Adj x y ∧ ¬(x=v ∧ y=u) ∧ ¬(x=u ∧ y=v)
  let J : SimpleGraph D.H := {
    Adj := E
    symm := by
      intro x y h
      exact ⟨D.J.symm h.1,fun t => h.2.2 t.symm,fun t => h.2.1 t.symm⟩
    loopless := fun x f => D.J.loopless x f.1 }
  let W := {D with J := J}
  have cov : W.Cover F := by
    intro w hw x
    rcases m.bad.1 w hw x with f|g|⟨z,edge,h⟩
    · exact .inl f
    · exact .inr (.inl g)
    · by_contra no
      have f : ¬ (∃ i ∈ D.A w, F.f i x) := fun t => no (.inl t)
      have g : ¬ (∃ j ∈ D.B w, F.g j x) := fun t => no (.inr (.inl t))
      apply no
      refine .inr (.inr ⟨z,⟨edge,?_,?_⟩,h⟩)
      · intro t;exact n (.inl ⟨x,by rw [← t.2];exact h,by rw [← t.1];exact f,by rw [← t.1];exact g⟩)
      · intro t;exact n (.inr ⟨x,by rw [← t.2];exact h,by rw [← t.1];exact f,by rw [← t.1];exact g⟩)
  have le : gamma (closed D.J) D.R ≤ gamma (closed J) D.R :=
    pull _ _ id id _ _ (fun _ h => h) (fun _ _ h => h.imp id (fun t => t.1))
  have bad : W.Bad F p := ⟨cov,m.bad.2.trans_le (Nat.mul_le_mul_left _ le)⟩
  have t := m.fourth W bad rfl rfl rfl
  have lt : W.edges < D.edges := by
    have aux (K : SimpleGraph D.H) (subE : ∀ i j, K.Adj i j → D.J.Adj i j)
        (no : ¬ K.Adj v u) : ({ D with J := K } : Stock X Y).edges < D.edges := by
      apply card_lt_card
      constructor
      · intro z hz
        obtain ⟨a,b⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨a,subE _ _ b⟩
      · intro sub
        have g := sub (show (v,u) ∈ (D.R ×ˢ D.R).filter (fun z => D.J.Adj z.1 z.2)
          from mem_filter.mpr ⟨mem_product.mpr ⟨r,s⟩,e⟩)
        exact no (mem_filter.mp g).2
    exact aux J (fun _ _ f => f.1) (fun h => h.2.1 ⟨rfl,rfl⟩)
  exact Nat.not_le_of_lt lt t
end
end Relative.Stock
