import Relative.NineBridge
namespace Relative.NineCheck
open Finset Saturation OneBlock Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {e : V ≃ X} {G : M}

def Hazard (F : Frame X) (e : V ≃ X) (G : M) (k : Color) :=
  Has F e (front k) ∧ ∀ y, tag y = 0 → y ≠ 0 → Has F e (back G k y)

theorem dangerous (h : Valid F) (g : Realizes F e G) {k : Color} (nz : k ≠ 0)
    (t : Hazard F e G k) : risk G k :=
  ⟨nz,forbid h g t.1,fun y a b => ⟨forbid h g (t.2 y a b),
      separateMasks h g t.1 (t.2 y a b)⟩⟩

theorem external (h : Valid F) (g : Realizes F e G) (a : check G)
    {k} (nz : k ≠ 0) (off : ¬ Hazard F e G k) {s} (m : s ∈ F.2)
    (full : Full (color e) k s) :
    ∃ y, color e y = 0 ∧ y ∉ s ∧ (Tip F (color e) y → SafeExt F (color e) y k) := by
  by_contra! n
  have center : e 0 ∈ s := by
    by_contra q
    obtain ⟨t,_⟩ := n _ ((atLabel e 0).trans tags.2.1) q
    exact t.2 (whole g a.1)
  have missing : ∃ j, tag j = 0 ∧ e j ∉ s := by
    by_contra! f
    obtain ⟨i,j,_,_,_,_,_,all⟩ := others k nz
    obtain ⟨u,l,r⟩ := (basis h g a).supply i
    obtain ⟨v,p,q⟩ := (basis h g a).supply j
    apply noThree h e m l p
    intro z
    rcases all (tag z) with b|b|b|b
    · exact .inl (f z b)
    · exact .inl (full _ ((atLabel e z).trans b))
    · exact .inr (.inl (r _ ((atLabel e z).trans b)))
    exact .inr (.inr (q _ ((atLabel e z).trans b)))
  have rear y (z : tag y = 0) (p : e y ∉ s) : Has F e (back G k y) := by
    obtain ⟨_,l⟩ := n _ ((atLabel e y).trans z) p
    unfold SafeExt at l;push Not at l
    obtain ⟨u,b,r⟩ := l
    refine ⟨u,b,?_⟩
    intro i t
    simp [back] at t
    exact r _ ((atLabel e i).trans_ne t.1.1) ((atLabel e i).trans_ne t.1.2)
      (by rw [← g,t.2];decide)
  apply off
  constructor
  · refine ⟨s,m,?_⟩
    intro i t;simp [front] at t
    exact t.elim (fun f => f.symm ▸ center) (fun f => full _ ((atLabel e i).trans f))
  intro y z y0
  by_cases p : e y ∈ s
  swap
  · exact rear y z p
  obtain ⟨j,f,jm⟩ := missing
  have j0 : j ≠ 0 := fun l => jm (l.symm ▸ center)
  have jy : j ≠ y := fun l => jm (l.symm ▸ p)
  obtain ⟨u,b,r⟩ := rear j f jm
  exfalso
  apply noThree h e m b (h.2.2.1 (e j))
  intro i
  by_cases z' : tag i = 0
  · rcases tags.2.2 j y f z j0 y0 jy i z' with rfl|rfl|rfl
    · exact .inl center
    · exact .inr (.inr (h.1 _))
    exact .inl p
  by_cases t : tag i = k
  · exact .inl (full _ ((atLabel e i).trans t))
  by_cases q : G j i = true
  · exact .inr (.inr ((g _ _).mp q))
  exact .inr (.inl (r i (by simp [back,z',t,q])))

theorem rule (h : Valid F) (g : Realizes F e G) (a : check G)
    (off : ∀ k, k ≠ 0 → ¬ Hazard F e G k) : Rule F (color e) := by
  refine ⟨basis h g a,⟨_,(atLabel e 0).trans tags.2.1,whole g a.1⟩,?_,?_,?_,?_,
    protectReal h g a,fun _ t _ m f => external h g a t (off _ t) m f⟩
  · intro k
    obtain ⟨i,m⟩ := tags.1 k
    exact ⟨_,(atLabel e i).trans m⟩
  · intro y t k nz full
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,m,b⟩ := (a.2.2.1 y (tips g t) k nz).1
    exact absurd ((g _ _).mpr (full _ ((atLabel e z).trans m))) (by rw [b];decide)
  · intro y t k nz i j
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [atLabel]
    intro u v q b d f
    rcases (a.2.2.1 y (tips g t) k nz).2.1 with l|⟨ne,s⟩
    · obtain ⟨z,p,r1,r2,r3⟩ := l i j u v q b d
      have w := f (e z) ((atLabel e z).trans p)
      rw [← g y z,← g i z,← g j z,r1,r2,r3] at w; simp at w
    exact ⟨narrow h g a s,ne⟩
  intro y t i
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [atLabel]
  intro p k nz k3
  obtain ⟨z,b,j,w⟩ := (a.2.2.1 y (tips g t) k nz).2.2 k3 i p
  exact ⟨_,(atLabel e z).trans b,by rw [← g,j];decide,by rw [← g,w];decide⟩

theorem safeBound (h : Valid F) (g : Realizes F e G) (a : safe G) :
    (sys F h).Bound 4 := OneBlock.product h (rule h g a.1
      (fun _ nz l => a.2 _ (dangerous h g nz l)))

def rotation (i : R) : V ≃ V :=
  ⟨rot i,rot i,involution i,involution i⟩

theorem rotated (g : Realizes F e G) (i : R) :
    Realizes F ((rotation i).trans e) (turn G i) := fun _ _ => g _ _

theorem cycleBound (h : Valid F) (g : Realizes F e G) (a : cyclic G) :
    (sys F h).Bound 4 := by
  by_contra fail
  have pickOne (i : R) : ∃ k : K, Hazard F ((rotation i).trans e) (turn G i) (pick k) := by
    have z : ∃ k, k ≠ 0 ∧ Hazard F ((rotation i).trans e) (turn G i) k := by
      by_contra! no
      exact fail (OneBlock.product h (rule h (rotated g i) (a.1 i).1 no))
    obtain ⟨k,n,t⟩ := z
    have not3 : k ≠ 3 := fun u => (a.1 i).2 (u ▸ dangerous h (rotated g i) n t)
    have q : ∀ t : Color, t ≠ 0 → t ≠ 3 → ∃ b, pick b = t := by decide
    obtain ⟨b,rfl⟩ := q k n not3
    exact ⟨b,t⟩
  obtain ⟨i,u⟩ := pickOne 0
  obtain ⟨j,v⟩ := pickOne 1
  have first : Has F e (front (pick i)) := u.1
  have lift (s : Mask) (l : Has F ((rotation 1).trans e) s) :
      Has F e (fun z => s (rot 1 z)) := by
    obtain ⟨w,t,m⟩ := l
    refine ⟨w,t,?_⟩
    intro y q
    have r : e (rot 1 (rot 1 y)) ∈ w := m (rot 1 y) q
    rwa [involution] at r
  apply separateMasks h g first _ (a.2 i j)
  by_cases q : i = j
  · rw [show second G i j = fun z => back (turn G 1) (pick j) 2 (rot 1 z) from funext (fun _ => if_pos q)]
    exact lift _ (v.2 2 (by decide) (by decide))
  rw [show second G i j = fun z => front (pick j) (rot 1 z) from funext (fun _ => if_neg q)]
  exact lift _ v.1
end
end Relative.NineCheck
