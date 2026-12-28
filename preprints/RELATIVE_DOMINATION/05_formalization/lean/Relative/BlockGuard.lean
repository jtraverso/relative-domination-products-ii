import Relative.SingletonMove
namespace Relative.OneBlock
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} {F : Frame X} {c : X → Color} {d r : Local X}

def Guard (F : Frame X) (c : X → Color) (r : Local X) :=
  ∃ y, c y = 0 ∧ ¬ sees F r y ∧ ∀ d, Threat F c r d → y ∉ d.a

theorem narrowGuard (t : Tight F c r) (a : 0 ∉ occ c r) (n : Narrow F c)
    (sub : loose c r ⊆ {3}) : Guard F c r := by
  obtain ⟨z,m,f,u,l,v⟩ := n
  refine ⟨z,m,?_,fun d g b => (tip g.1 b m).2 f⟩
  have nz i (b : i ∈ r.a) : c i ≠ 0 := fun e => a (mem_image.mpr ⟨i,b,e⟩)
  intro q
  rcases hit q with ⟨i,b,j⟩|⟨s,b,w,k⟩
  · exact u i (nz i b) j
  have card : r.b.card ≤ (loose c r).card := by
    have z := card_sdiff_add_card_inter r.p (occ c r)
    have y : (r.p ∩ occ c r).card ≤ r.a.card :=
      (card_le_card inter_subset_right).trans card_image_le
    have e := t.size
    unfold loose;omega
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_singleton]
    exact le_trans (card_pos.mpr (show r.b.Nonempty from ⟨s,b⟩)) card)
  have j : 3 ∈ loose c r := by simp [eq]
  have only := eq_of_subset_of_card_le (singleton_subset_iff.mpr b)
    (by rw [eq] at card;simpa using card)
  apply l s w _ k
  intro y e
  rcases hit (t.done _ (mem_sdiff.mp j).1 y e) with ⟨i,p,o⟩|⟨i,p,_,o⟩
  · exact (v _ (nz i p) (fun h => (mem_sdiff.mp j).2 (mem_image.mpr ⟨i,p,h⟩)) _ e o).elim
  rw [← only,mem_singleton] at p
  exact p ▸ o

theorem singletonGuard (t : Tight F c r) (a : 0 ∉ occ c r)
    (h : Threat F c r d) (n : Narrow F c)
    (one : 1 ∈ d.p) (two : 2 ∈ d.p) : Guard F c r := by
  apply narrowGuard t a n
  intro i j
  obtain ⟨p,_⟩ := mem_sdiff.mp j
  have nz : i ≠ 0 := fun q => t.no (q ▸ p)
  have f : i ∉ d.p := fun m => disjoint_left.mp h.2.2
    (mem_sdiff.mpr ⟨m,disjoint_left.mp h.2.1 j⟩) p
  have all : ∀ i : Color, i ≠ 0 → i ≠ 1 → i ≠ 2 → i = 3 := by decide
  exact mem_singleton.mpr (all i nz (fun q => f (q.symm ▸ one)) (fun q => f (q.symm ▸ two)))

theorem rescue (h : Valid F) (t : Tight F c d) {y} (m : y ∈ d.a)
    {k} (all : ∀ z, c z ≠ 0 → c z ≠ k → c z ∈ loose c d)
    (sz : d.p.card ≤ 2) : ¬ SafeExt F c y k := by
  intro ex
  let E : Local X := ⟨d.a.erase y,d.b,∅⟩
  have bound : (pool F E).card ≤ 1 := (cost _ _).trans (by
    change (d.a.erase y).card + d.b.card ≤ 1
    have l := t.size
    have p := card_erase_add_one m
    omega)
  have pick : ∃ s ∈ F.2, ∀ a ∈ pool F E, a = s := by
    by_cases v : (pool F E).Nonempty
    · obtain ⟨s,q⟩ := v
      exact ⟨_,member h E q,fun _ j => card_le_one.mp bound _ j _ q⟩
    exact ⟨_,h.2.2.1 y,fun i l => (v ⟨i,l⟩).elim⟩
  obtain ⟨s,l,f⟩ := pick
  obtain ⟨z,n,q,b,p⟩ := ex s l
  apply p
  have w : sees F E z := by
    rcases hit (t.done _ (mem_sdiff.mp (all z n q)).1 z rfl) with ⟨i,u,v⟩|⟨i,u,g,v⟩
    · exact real (mem_erase.mpr ⟨fun e => b (e ▸ v),u⟩) v
    exact ⟨i,mem_union_right _ (mem_filter.mpr ⟨u,g⟩),v⟩
  obtain ⟨i,u,v⟩ := w
  exact f i u ▸ v

theorem rescueReal (h : Valid F) (t : Tight F c d) {y} (m : y ∈ d.a) (z0 : c y = 0)
    {k} (nz : k ≠ 0) (off : k ∉ loose c d) (has : ∃ i, c i = k)
    (all : ∀ z, c z ≠ 0 → c z ≠ k → c z ∈ loose c d) : ¬ Safe F c y k := by
  intro ex
  by_cases b : k ∈ occ c d
  swap
  · have small := overlap (d.p) {k} t.no (by simp [nz.symm])
      (disjoint_singleton_right.mpr (by
        intro l
        exact off (mem_sdiff.mpr ⟨l,b⟩)))
    obtain ⟨i,l⟩ := has
    apply rescue h t m all (by simpa using small)
    intro s u
    obtain ⟨z,n,p,r,_,w⟩ := ex i l s u
    exact ⟨z,n,p,r,w⟩
  obtain ⟨i,u,p⟩ := mem_image.mp b
  let E : Local X := ⟨(d.a.erase y).erase i,d.b,∅⟩
  have iy : i ≠ y := fun q => nz (p.symm.trans ((congrArg c q).trans z0))
  have bound : (pool F E).card ≤ 1 := (cost _ _).trans (by
    change ((d.a.erase y).erase i).card + d.b.card ≤ 1
    have l := t.size
    have k := bound3 t
    have r := card_erase_add_one m
    have f := card_erase_add_one (show i ∈ d.a.erase y from mem_erase.mpr ⟨iy,u⟩)
    omega)
  have pick : ∃ s ∈ F.2, ∀ a ∈ pool F E, a = s := by
    by_cases v : (pool F E).Nonempty
    · obtain ⟨s,q⟩ := v
      exact ⟨_,member h E q,fun _ j => card_le_one.mp bound _ j _ q⟩
    exact ⟨_,h.2.2.1 y,fun i l => (v ⟨i,l⟩).elim⟩
  obtain ⟨s,l,f⟩ := pick
  obtain ⟨z,n,q,b',p',o⟩ := ex i p s l
  apply o
  have w : sees F E z := by
    rcases hit (t.done _ (mem_sdiff.mp (all z n q)).1 z rfl) with ⟨j,u,v⟩|⟨j,u,g,v⟩
    · exact real (mem_erase.mpr ⟨fun e => p' (e ▸ v),mem_erase.mpr ⟨fun e => b' (e ▸ v),u⟩⟩) v
    exact ⟨j,mem_union_right _ (mem_filter.mpr ⟨u,g⟩),v⟩
  obtain ⟨j,u',v⟩ := w
  exact f j u' ▸ v

theorem watch (h : Valid F) (g : Rule F c) (t : Tight F c r)
    (a : 0 ∉ occ c r) : Guard F c r := by
  by_contra ng
  have wide (d) (w : Threat F c r d) (z : 0 ∈ occ c d) : 2 ≤ (loose c d).card := by
    rcases looseCases g w.1 z with l|⟨k,_,n,_,i,j⟩
    · exact l
    exact (ng (singletonGuard t a w n i j)).elim
  have lost y (b : c y = 0) (n : ¬sees F r y) : ∃ d, Threat F c r d ∧ y ∈ d.a := by
    by_contra! no
    exact ng ⟨y,b,n,no⟩
  obtain ⟨y,b,n⟩ := t.hole
  obtain ⟨d,w,p⟩ := lost y b n
  have sz : r.p.card ≤ 1 := by
    have e := wide _ w (mem_image.mpr ⟨y,p,b⟩)
    have u := overlap (loose c d) r.p (fun j => w.1.no (mem_sdiff.mp j).1) t.no w.2.2
    change (loose c d).card + r.p.card ≤ 3 at u
    omega
  have rs := t.size
  have pos : 0 < r.p.card := by
    by_contra! q
    obtain ⟨i,o,fc⟩ := g.core
    obtain ⟨d',w',p'⟩ := lost i o (by
      intro m
      rcases hit m with ⟨j,e,_⟩|⟨j,e,_⟩
      · have u := card_pos.mpr (show r.a.Nonempty from ⟨j,e⟩);omega
      have u := card_pos.mpr (show r.b.Nonempty from ⟨j,e⟩);omega)
    exact (tip w'.1 p' o).2 fc
  obtain ⟨k,q⟩ := card_eq_one.mp (show r.p.card = 1 by omega)
  have kp : k ∈ r.p := by simp [q]
  have nz : k ≠ 0 := fun e => t.no (e ▸ kp)
  have off d (w : Threat F c r d) : k ∉ loose c d :=
    fun m => disjoint_left.mp w.2.2 m kp
  have other d (w : Threat F c r d) (z : 0 ∈ occ c d) (x) (i : c x ≠ 0) (j : c x ≠ k) :
      c x ∈ loose c d := by
    have u := wide d w z
    by_contra e
    have l := overlap (loose c d) {k,c x} (fun f => w.1.no (mem_sdiff.mp f).1)
      (by simp [nz.symm,i.symm]) (disjoint_left.mpr (by
        intro l a' b'
        simp only [mem_insert,mem_singleton] at b'
        rcases b' with rfl|rfl
        · exact off _ w a'
        exact e a'))
    rw [card_pair j.symm] at l
    change (loose c d).card + 2 ≤ 3 at l
    omega
  by_cases realRow : r.a.Nonempty
  · obtain ⟨i,f⟩ := realRow
    have u := card_pos.mpr (show r.a.Nonempty from ⟨i,f⟩)
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr f)
      (by rw [card_singleton];omega)
    have no : c i ≠ 0 := fun e => a (mem_image.mpr ⟨i,f,e⟩)
    have ik := mem_singleton.mp (show c i ∈ {k} by rw [← q];exact t.sel _ f no)
    obtain ⟨x,i0,l,s⟩ := g.guardReal i no
    obtain ⟨d',w',m⟩ := lost x i0 (by
      intro v
      obtain ⟨j,p',j'⟩ := row v (card_eq_zero.mp (by omega))
      rw [← eq,mem_singleton] at p'
      exact l (p' ▸ j'))
    rw [ik] at s
    exact rescueReal h w'.1 m i0 nz (off _ w') (g.onto k)
      (other _ w' (mem_image.mpr ⟨x,m,i0⟩)) (s (tip w'.1 m i0))
  have ar := not_nonempty_iff_eq_empty.mp realRow
  rw [ar,card_empty] at rs
  obtain ⟨s,eq⟩ := card_eq_one.mp (show r.b.card = 1 by omega)
  have covered (i) (u : c i = k) : s ∈ F.2 ∧ i ∈ s := by
    rcases hit (t.done k kp i u) with ⟨j,b',_⟩|⟨j,b',g'⟩
    · exact (realRow ⟨j,b'⟩).elim
    rw [eq,mem_singleton] at b'
    exact b' ▸ g'
  obtain ⟨i,u⟩ := g.onto k
  obtain ⟨x,f,l,o⟩ := g.guardExt k nz s (covered i u).1 (fun j a' => (covered j a').2)
  obtain ⟨d',w',m⟩ := lost x f (by
    intro v
    rcases hit v with ⟨j,b',_⟩|⟨j,b',_,n'⟩
    · exact (realRow ⟨j,b'⟩).elim
    rw [eq,mem_singleton] at b'
    exact l (b' ▸ n'))
  have skip : k ∉ d'.p := by
    intro v
    apply off _ w'
    exact mem_sdiff.mpr ⟨v,disjoint_left.mp w'.2.1 (mem_sdiff.mpr ⟨kp,by simp [occ,ar]⟩)⟩
  have small := overlap d'.p {k} w'.1.no (by simp [nz.symm]) (disjoint_singleton_right.mpr skip)
  apply rescue h w'.1 m (other _ w' (mem_image.mpr ⟨x,m,f⟩)) _ (o (tip w'.1 m f))
  rw [card_singleton] at small;omega

theorem product (h : Valid F) (g : Rule F c) : (sys F h).Bound 4 := by
  apply bound (c := c) h
  exact ⟨g.toBasis,fun _ _ t s a b _ v => pair g t s a b v,fun _ => watch h g⟩
end
end Relative.OneBlock
