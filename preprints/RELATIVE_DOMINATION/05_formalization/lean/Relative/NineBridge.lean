import Relative.Cycles
namespace Relative.NineCheck
open Finset Saturation OneBlock Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {e : V ≃ X} {G : M}

def Realizes (F : Frame X) (e : V ≃ X) (G : M) :=
  ∀ i j, G i j = true ↔ e j ∈ F.1 (e i)
def color (e : V ≃ X) (x : X) := tag (e.symm x)
def Has (F : Frame X) (e : V ≃ X) (s : Mask) :=
  ∃ t ∈ F.2, ∀ i, s i = true → e i ∈ t

theorem atLabel (e : V ≃ X) (i : V) : color e (e i) = tag i := by simp [color]

theorem noThree (h : Valid F) (e : V ≃ X) {a b d : Finset X}
    (u : a ∈ F.2) (v : b ∈ F.2) (w : d ∈ F.2)
    (cov : ∀ i, e i ∈ a ∨ e i ∈ b ∨ e i ∈ d) : False := by
  have size := h.2.2.2 {a,b,d} (insert_subset u
    (insert_subset v (singleton_subset_iff.mpr w))) (by
      intro x _
      obtain ⟨i,rfl⟩ := e.surjective x
      rcases cov i with q|q|q
      · exact ⟨_,mem_insert_self ..,q⟩
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),q⟩
      exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),q⟩)
  exact absurd (size.trans card_le_three) (by decide)

theorem forbid (h : Valid F) (g : Realizes F e G) {s} (a : Has F e s) : ¬ denied G s := by
  obtain ⟨t,m,f⟩ := a
  rintro ⟨i,j,l⟩
  exact noThree h e m (h.2.2.1 (e i)) (h.2.2.1 (e j)) fun z =>
    (l z).imp (f z) (fun d => d.imp (g i z).mp (g j z).mp)

theorem separateMasks (h : Valid F) (g : Realizes F e G) {s t}
    (a : Has F e s) (b : Has F e t) : ¬ clash G s t := by
  obtain ⟨u,m,f⟩ := a
  obtain ⟨v,n,q⟩ := b
  rintro ⟨i,l⟩
  exact noThree h e m n (h.2.2.1 (e i)) fun z =>
    (l z).imp (f z) (fun d => d.imp (q z) (g i z).mp)

theorem whole (g : Realizes F e G) {i k} (t : edge G i k) :
    Full (color e) k (F.1 (e i)) := by
  intro y a
  obtain ⟨j,rfl⟩ := e.surjective y
  rw [atLabel] at a
  exact (g i j).mp (t j a)

theorem tips (g : Realizes F e G) {i} (a : Tip F (color e) (e i)) : weak G i :=
  ⟨(atLabel e i).symm.trans a.1,fun f => a.2 (whole g f)⟩

theorem basis (h : Valid F) (g : Realizes F e G) (a : check G) :
    Basis F (color e) := by
  have other (i) (u : color e i ≠ 0) : Full (color e) (color e i) (F.1 i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [atLabel] at u ⊢
    exact whole g (a.2.1 j u)
  refine ⟨?_,other⟩
  intro k
  by_cases q : k = 0
  · subst k;exact ⟨_,h.2.2.1 _,whole g a.1⟩
  obtain ⟨j,l⟩ := tags.1 k
  have t := (atLabel e j).trans l
  exact ⟨_,h.2.2.1 _,t ▸ other _ (t.trans_ne q)⟩

theorem narrow (h : Valid F) (g : Realizes F e G) (a : check G) (l : side G) :
    Narrow F (color e) := by
  refine ⟨_,(atLabel e 0).trans tags.2.1,whole g a.1,?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [atLabel]
    intro t;rw [← g,l.1 j t];decide
  · intro s m f n
    apply forbid h g (s := front 3) _ l.2.1
    refine ⟨s,m,?_⟩
    intro i p
    simp [front] at p
    rcases p with rfl|u
    · exact n
    exact f _ ((atLabel e i).trans u)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [atLabel]
  intro t u x
  obtain ⟨v,rfl⟩ := e.surjective x
  rw [atLabel];intro q
  rw [← g,l.2.2 _ t u _ q];decide

theorem protectReal (h : Valid F) (g : Realizes F e G) (a : check G)
    (i) (m : color e i ≠ 0) :
    ∃ y, color e y = 0 ∧ y ∉ F.1 i ∧ (Tip F (color e) y → Safe F (color e) y (color e i)) := by
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [atLabel] at m ⊢
  obtain ⟨y,t,n,p⟩ := a.2.2.2 i m
  refine ⟨e y,(atLabel e y).trans t,by rw [← g,n];decide,?_⟩
  intro q j
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [atLabel]
  intro eq s l
  by_contra! no
  apply forbid h g _ (p (tips g q) j eq)
  refine ⟨s,l,?_⟩
  intro z r
  simp [room,back] at r
  obtain ⟨⟨⟨b,c⟩,d⟩,f⟩ := r
  exact no (e z) ((atLabel e z).trans_ne b) ((atLabel e z).trans_ne c)
    (by rw [← g,d];decide) (by rw [← g,f];decide)
end
end Relative.NineCheck
