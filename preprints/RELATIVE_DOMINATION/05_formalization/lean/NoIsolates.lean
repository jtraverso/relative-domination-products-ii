import Layouts
import Relative.RealList
import Relative.RealCases
import Relative.RealSound
namespace Relative.Saturation
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem checkedMatrices {F : Frame X9} (h : Valid F) (i : NineCheck.Index)
    (u : X9 ≃ X9) (m : NineCheck.Realizes F u (NineCheck.graph i)) : (sys F h).Bound 4 := by
  have p := NineCheck.catalog i
  unfold NineCheck.passed at p
  split at p
  · exact NineCheck.cycleBound h m p
  exact NineCheck.safeBound h m p

theorem noIsolates {F : Frame X9} (h : Saturated F) (a : isolated F = ∅) :
    (sys F h.1).Bound 4 := by
  by_cases sp : Sparse F
  swap
  · exact packed h.1 sp
  obtain ⟨D,f,m⟩ := layout h.1
  rcases shapes h sp (by simp [a]) m with s|s
  swap
  · exact s
  rcases s with ⟨_,n,z,q,b⟩|⟨e,_⟩|⟨e,_⟩
  · obtain ⟨v,u,t⟩ := NineCheck.chooseBest F a n q
    exact NineCheck.sound h sp m n q u t (fun i l r => (b i l r).1)
      (checkedMatrices h.1) _ (NineCheck.initial h.1 m u) NineCheck.checked
  · simp [a] at e
  simp [a] at e

theorem residualIsolates : Claim 9 ↔
    ∀ F : Frame X9, ∀ h : Saturated F, Hard F → Unpaid F → (isolated F).Nonempty →
    ∀ D f, Layout F D f → Shapes F D f → (sys F h.1).Bound 4 := by
  rw [layoutGate]
  constructor
  · exact fun p F h a b _ => p F h a b
  intro p F h a b
  by_cases w : (isolated F).Nonempty
  · exact p F h a b w
  exact fun _ _ _ _ => noIsolates h (not_nonempty_iff_eq_empty.mp w)

/-- The partner and both exterior vertex sets are unrestricted. -/
theorem noIsolatesProduct {V H : Type} [Fintype V] [Fintype H]
    (G : SimpleGraph V) (J : SimpleGraph H) (U : Finset V) (R : Finset H)
    (size : U.card = 9) (rank : 4 ≤ gamma (closed G) U)
    (adjacent : ∀ u ∈ U, ∃ v ∈ U, G.Adj u v) :
    4 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) := by
  let e : X9 ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_coe,size];rfl)
  let tr (v : V) := univ.filter (fun x : X9 => closed G v (e x).val)
  let F : Frame X9 := (fun x => tr (e x).val, univ.image tr)
  have valid : Valid F := by
    refine ⟨fun x => mem_filter.mpr ⟨mem_univ _,self _ _⟩,
      fun x y h => mem_filter.mpr ⟨mem_univ _,sym G _ _ (mem_filter.mp h).2⟩,
      fun x => mem_image_of_mem tr (mem_univ (e x).val),?_⟩
    intro S sub cover
    have rows (a : S) : ∃ v, tr v = a.val := by
      obtain ⟨v,_,b⟩ := mem_image.mp (sub a.property)
      exact ⟨v,b⟩
    choose r hr using rows
    have d : Dominates (closed G) (univ.image r) U := by
      intro y m
      obtain ⟨i,t⟩ := e.surjective (⟨y,m⟩ : U)
      obtain ⟨a,b,u⟩ := cover i trivial
      let j : S := ⟨a,b⟩
      have z : i ∈ tr (r j) := by rw [hr];exact u
      have w := (mem_filter.mp z).2
      rw [t] at w
      exact ⟨_,mem_image_of_mem r (mem_univ j),w⟩
    apply rank.trans
    exact (gamma_le d).trans (card_image_le.trans_eq (by simp))
  obtain ⟨B,le,sat⟩ := extend F valid
  have bound : (sys B sat.1).Bound 4 := by
    apply noIsolates sat
    apply eq_empty_iff_forall_notMem.mpr
    intro i z
    obtain ⟨y,t,j⟩ := adjacent _ (e i).property
    obtain ⟨k,q⟩ := e.surjective (⟨y,t⟩ : U)
    have w : k ∈ F.1 i := mem_filter.mpr ⟨mem_univ _,.inr (by rw [q];exact j)⟩
    have v : k ∈ B.1 i := le.1 i w
    rw [iso i z,mem_singleton] at v
    subst k
    have eq := congrArg Subtype.val q
    change (e i).val = y at eq
    rw [← eq] at j
    exact G.loopless _ j
  let label (v : V) : X9 ⊕ Finset X9 :=
    if m : v ∈ U then .inl (e.symm ⟨v,m⟩) else .inr (tr v)
  have on (u : U) : label u.val = .inl (e.symm u) := by simp [label,u.property]
  apply System.productOfBound _ _ (inherit valid sat.1 le bound) G J U R label
  · exact fun x => ⟨_,(e x).property,by rw [on,e.symm_apply_apply]⟩
  · intro v u x t a
    have z : (e x).val = u := by
      unfold label at t
      split at t
      next m => rw [← Sum.inl.inj t,e.apply_symm_apply]
      next => cases t
    by_cases m : v ∈ U
    · rw [show label v = .inl (e.symm ⟨v,m⟩) from on ⟨v,m⟩]
      change x ∈ tr (e (e.symm ⟨v,m⟩)).val
      rw [e.apply_symm_apply]
      exact mem_filter.mpr ⟨mem_univ _,by rw [z];exact a⟩
    · rw [show label v = .inr (tr v) from dif_neg m]
      exact ⟨mem_image_of_mem tr (mem_univ v),mem_filter.mpr ⟨mem_univ _,by rw [z];exact a⟩⟩
end
end Relative.Saturation
