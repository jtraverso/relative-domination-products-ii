import Relative.TightDonors
namespace Relative.OneBlock
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {c : X → Color} {d r : Local X}

theorem others : ∀ k : Color, k ≠ 0 → ∃ i j : Color, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
    i ≠ k ∧ j ≠ k ∧ ∀ l : Color, l = 0 ∨ l = k ∨ l = i ∨ l = j := by decide

theorem single (g : Rule F c) (t : Tight F c d) (a : 0 ∈ occ c d)
    {k} (l : loose c d = {k}) :
    Narrow F c ∧ k ≠ 3 ∧ 1 ∈ d.p ∧ 2 ∈ d.p := by
  have z := looseSize t a
  rw [l,card_singleton] at z
  have u : (occ c d).card ≤ d.a.card := card_image_le
  have s := t.size
  have e : d.b = ∅ := card_eq_zero.mp (by omega)
  have inj : Set.InjOn c ↑d.a := card_image_iff.mp (show (occ c d).card = d.a.card by omega)
  have pick (j) : ∃ i, c i = j ∧ ∀ y ∈ d.a, c y = j → y = i := by
    by_cases w : j ∈ occ c d
    · obtain ⟨i,b,rfl⟩ := mem_image.mp w
      exact ⟨i,rfl,fun y q m => inj q b m⟩
    obtain ⟨i,h⟩ := g.onto j
    exact ⟨i,h,fun y q m => (w (mem_image.mpr ⟨y,q,m⟩)).elim⟩
  have h : k ∈ loose c d := by rw [l];exact mem_singleton_self _
  obtain ⟨b,n⟩ := mem_sdiff.mp h
  have ne : k ≠ 0 := fun f => t.no (f ▸ b)
  obtain ⟨i,j,fi,fj,ij,ik,jk,all⟩ := others k ne
  obtain ⟨y,m,f⟩ := mem_image.mp a
  obtain ⟨v,r,p⟩ := pick i
  obtain ⟨w,q,o⟩ := pick j
  have hitK (z) (d' : c z = k) : ∃ x ∈ d.a, z ∈ F.1 x := row (t.done _ b _ d') e
  have w' := tip t m f
  obtain ⟨nn,k3⟩ := g.rainbow _ w' _ ne v w (r.trans_ne fi) (q.trans_ne fj)
    (by rw [r,q];exact ij) (r.trans_ne ik) (q.trans_ne jk) (by
      intro z d'
      obtain ⟨x,g',u'⟩ := hitK _ d'
      rcases all (c x) with d''|d''|d''|d''
      · exact .inl ((inj g' m (d''.trans f.symm)) ▸ u')
      · exact (n (mem_image.mpr ⟨x,g',d''⟩)).elim
      · exact .inr (.inl (p x g' d'' ▸ u'))
      exact .inr (.inr (o x g' d'' ▸ u')))
  refine ⟨nn,k3,?_⟩
  by_contra no
  obtain ⟨i,r,p⟩ := pick 3
  obtain ⟨z,b',d',n'⟩ := g.short _ w' _ r _ ne k3
  obtain ⟨x,xm,xz⟩ := hitK z b'
  have x0 : c x ≠ 0 := fun q => d' (inj xm m (q.trans f.symm) ▸ xz)
  have x3 : c x ≠ 3 := fun q => n' (p x xm q ▸ xz)
  have xk : c x ≠ k := fun q => n (mem_image.mpr ⟨x,xm,q⟩)
  have two : ∀ i j : Color, i ≠ 0 → i ≠ 3 → j ≠ 0 → j ≠ 3 → i ≠ j →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  have t' := t.sel x xm x0
  rcases two _ _ x0 x3 ne k3 xk with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact no ⟨h1 ▸ t',h2 ▸ b⟩
  exact no ⟨h2 ▸ b,h1 ▸ t'⟩

theorem looseCases (g : Rule F c) (t : Tight F c d) (a : 0 ∈ occ c d) :
    2 ≤ (loose c d).card ∨
    ∃ k, loose c d = {k} ∧ Narrow F c ∧ k ≠ 3 ∧ 1 ∈ d.p ∧ 2 ∈ d.p := by
  by_cases q : 2 ≤ (loose c d).card
  · exact .inl q
  have u : (occ c d).card ≤ d.a.card := card_image_le
  have s := t.size
  have z := looseSize t a
  obtain ⟨k,e⟩ := card_eq_one.mp (show (loose c d).card = 1 by omega)
  exact .inr ⟨k,e,single g t a e⟩

theorem pair (g : Rule F c) (t : Tight F c d) (s : Tight F c r)
    (a : 0 ∈ occ c d) (b : 0 ∈ occ c r) (v : Runs c r d) :
    ∃ k ∈ loose c d, k ∈ r.p := by
  by_contra! f
  have l := overlap _ _ (fun q => t.no (mem_sdiff.mp q).1) s.no
    (disjoint_left.mpr f : Disjoint (loose c d) r.p)
  have h := atLeastTwo g s b
  rcases looseCases g t a with z|⟨_,_,_,_,d1,d2⟩
  · unfold loose at z;omega
  have small : ∀ i : Color, i ≠ 0 → i ≠ 3 → i = 1 ∨ i = 2 := by decide
  have claim (i) (m : i ∈ loose c r) : i = 3 := by
    by_contra n
    have d' : i ∈ d.p := (small i (fun q => s.no (q ▸ (mem_sdiff.mp m).1)) n).elim
      (fun q => q.symm ▸ d1) (fun q => q.symm ▸ d2)
    exact f i (mem_sdiff.mpr ⟨d',disjoint_left.mp v m⟩) (mem_sdiff.mp m).1
  rcases looseCases g s b with z|⟨i,r',_,i3,_⟩
  · have q := card_le_card (show loose c r ⊆ {3} from fun i m => mem_singleton.mpr (claim i m))
    rw [card_singleton] at q;omega
  exact i3 (claim i (by simp [r']))
end
end Relative.OneBlock
