import Relative.MidReserve
namespace Relative.Packets.Middle
open Finset ShapeTree Saturation Absorb
open scoped Classical
noncomputable section

/-- Place each remaining row in one of the two complementary traces. -/
def distribute (P : List J → Prop) (l r : List J) : List J → Prop
  | [] => P l ∧ P r
  | i :: q => distribute P (i :: l) r q ∨ distribute P l (i :: r) q

namespace Position
variable {X : Type} [Fintype X] {F : Frame X} {x : X} {k : Idx} (p : Position F x k)

def has (a : List J) := ∃ s ∈ F.2, ∀ i ∈ a, p.v i ∈ s

theorem subset (a b : List J) (h : ∀ i ∈ b, i ∈ a) : p.has a → p.has b := by
  rintro ⟨s,l,f⟩
  exact ⟨s,l,fun i t => f i (h i t)⟩

theorem physical (a : List J) (i : J) (h : ∀ j ∈ a, contact k i j = true) : p.has a :=
  ⟨_,p.h.1.2.2.1 _,fun j b => (p.adj _ _).mpr (h j b)⟩

theorem triple (a b c : List J) (cov : ∀ i : J, i ∈ a ∨ i ∈ b ∨ i ∈ c) :
    p.has a → p.has b → p.has c → False := by
  rintro ⟨s,u,d⟩ ⟨t,w,e⟩ ⟨r,l,f⟩
  have h := p.h.1.2.2.2 {s,t,r} (insert_subset u (insert_subset w (singleton_subset_iff.mpr l))) (by
    intro y _
    obtain ⟨i,rfl⟩ := p.all y
    rcases cov i with h|h|h
    · exact ⟨_,mem_insert_self ..,d _ h⟩
    · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),e _ h⟩
    exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),f _ h⟩)
  exact absurd (h.trans card_le_three) (by decide)

theorem direction (a : List J) (i j : I)
    (w : some j ∈ a ∧ ∀ t, contact k (some i) t = true → t ∈ a) (l : p.has a) :
    p.add i j := by
  obtain ⟨s,u,d⟩ := l
  apply down p.h u
  refine insert_subset (d _ w.1) ?_
  intro y m
  obtain ⟨t,rfl⟩ := p.all y
  exact d _ (w.2 t ((p.adj (some i) t).mp m))

theorem conflict (a b : List J) (i j : I) (e : matrix k i j = false)
    (w : some j ∈ a ∧ ∀ t, contact k (some i) t = true → t ∈ a)
    (z : some i ∈ b ∧ ∀ t, contact k (some j) t = true → t ∈ b) :
    p.has a → p.has b → False :=
  fun l r => p.mismatch i j e (p.direction a i j w l) (p.direction b j i z r)

theorem pairChoice (i j : I) :
    p.has [some i,none] ∨ p.has [some j,none] ∨ p.has [some i,some j] := by
  have keyTrace (y : I) (b : p.key y) : p.has [some y,none] := by
    refine ⟨_,(mem_filter.mp b).2.2,?_⟩
    intro t l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_insert_self ..
  by_cases u : p.key i
  · exact .inl (keyTrace _ u)
  by_cases w : p.key j
  · exact .inr (.inl (keyTrace _ w))
  have tail (y) (n : ¬ p.key y) : p.blue y :=
    mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (p.e y).property).1,n⟩
  refine .inr (.inr ⟨_,p.pair _ (tail i u) _ (tail j w),?_⟩)
  intro t l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_singleton_self _)

theorem allocate {s t : Finset X} (hs : s ∈ F.2) (ht : t ∈ F.2) (l r q : List J)
    (L : ∀ i ∈ l, p.v i ∈ s) (R : ∀ i ∈ r, p.v i ∈ t)
    (g : ∀ i ∈ q, p.v i ∈ s ∨ p.v i ∈ t) : distribute p.has l r q := by
  induction q generalizing l r with
  | nil => exact ⟨⟨_,hs,L⟩,⟨_,ht,R⟩⟩
  | cons i q ih =>
    have a := ih
    have h := fun j (b : j ∈ q) => g j (List.mem_cons_of_mem _ b)
    rcases g i (by simp) with f|f
    · exact .inl (a _ _ (by simpa using And.intro f L) R h)
    exact .inr (a _ _ L (by simpa using And.intro f R) h)

theorem splitOff (a : List J) (i : J) (q : List J)
    (cov : i ∉ a ∧ ∀ j ∈ q, j ∉ a) :
    p.has a ∨ distribute p.has [i] [] q := by
  by_cases h : p.has a
  · exact .inl h
  right
  let z := a.toFinset.image p.v
  have notZ : z ∉ F.2 := fun u => h ⟨_,u,fun j b =>
    mem_image_of_mem _ (List.mem_toFinset.mpr b)⟩
  obtain ⟨S,d,m,w⟩ := Saturation.missing p.h z notZ
  have two : ∃ s ∈ F.2, ∃ t ∈ F.2, ∀ b ∈ S, b = s ∨ b = t := by
    by_cases f : S.Nonempty
    · obtain ⟨s,l⟩ := f
      by_cases n : S.card = 2
      · obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp n
        exact ⟨_,d (mem_insert_self ..),_,d (mem_insert_of_mem (mem_singleton_self _)),
          fun b c => (mem_insert.mp c).imp_right mem_singleton.mp⟩
      exact ⟨_,d l,_,d l,fun _ c => .inl (card_le_one.mp (show S.card ≤ 1 by omega) _ c _ l)⟩
    exact ⟨_,singles p.h x,_,singles p.h x,fun b c => (f ⟨b,c⟩).elim⟩
  obtain ⟨s,u,t,v,e⟩ := two
  have outside (j : J) (b : j ∉ a) : p.v j ∈ s ∨ p.v j ∈ t := by
    have inj : Function.Injective p.v := by
      intro d f l
      let c : J → C := fun j => if j = d then 0 else 1
      have eq := (p.atV c d).symm.trans ((congrArg (p.color c) l).trans (p.atV c f))
      by_contra n
      simp [c,Ne.symm n] at eq
    obtain ⟨b,l,f⟩ := w (p.v j) (by
      intro l
      obtain ⟨y,a,t⟩ := mem_image.mp l
      exact b ((inj t) ▸ List.mem_toFinset.mp a))
    rcases e b l with rfl|rfl
    · exact .inl f
    exact .inr f
  rcases outside i cov.1 with b|b
  · exact p.allocate u v _ _ q (by simpa using b) (by simp)
      (fun j l => outside j (cov.2 j l))
  exact p.allocate v u _ _ q (by simpa using b) (by simp)
    (fun j l => (outside j (cov.2 j l)).symm)

/-- The four suppliers may now be arbitrary traces. An attempted coloring
forces a trace through the markers and all rows of color 3. -/
theorem forceWatched {lite : Bool} (n : ¬ (sys F p.h.1).Bound 4) (c : J → C)
    (a b d e m : List J) (q : wide k c lite)
    (parts : ∀ i, (c i = 0 → i ∈ a) ∧ (c i = 1 → i ∈ b) ∧
      (c i = 2 → i ∈ d) ∧ (c i = 3 → i ∈ e))
    (markers : ∀ i ∈ m, (c i = 2 ∧ interior k c i) ∨ (c i = 3 ∧ (lite = true → i = none)))
    (ha : p.has a) (hb : p.has b) (hd : p.has d) (he : p.has e) : p.has m := by
  by_contra miss
  apply n
  apply p.watchedBound c q
  · have lift (t) (z) (l : p.has z) (u : ∀ i, c i = t → i ∈ z) :
        ∃ s ∈ F.2, Full (p.color c) t s := by
      obtain ⟨s,b,f⟩ := l
      refine ⟨s,b,?_⟩
      intro y h
      obtain ⟨i,rfl⟩ := p.all y
      rw [p.atV] at h
      exact f i (u i h)
    intro t
    rcases (show ∀ u : C, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by decide) t with rfl|rfl|rfl|rfl
    · exact lift _ _ ha (fun i => (parts i).1)
    · exact lift _ _ hb (fun i => (parts i).2.1)
    · exact lift _ _ hd (fun i => (parts i).2.2.1)
    · exact lift _ _ he (fun i => (parts i).2.2.2)
  intro s l h f
  apply miss
  refine ⟨s,l,?_⟩
  intro i r
  rcases markers i r with ⟨u,w⟩|u
  · exact h _ ⟨(p.atV c i).trans u,(p.innerRow c i).mpr w⟩
  refine f _ ⟨(p.atV c i).trans u.1,fun t => ?_⟩
  rw [u.2 t];rfl

theorem forceTrace (n : ¬ (sys F p.h.1).Bound 4) (c : J → C)
    (a b d e m : List J) (q : wide k c)
    (parts : ∀ i, (c i = 0 → i ∈ a) ∧ (c i = 1 → i ∈ b) ∧
      (c i = 2 → i ∈ d) ∧ (c i = 3 → i ∈ e))
    (markers : ∀ i ∈ m, (c i = 2 ∧ interior k c i) ∨ c i = 3)
    (ha : p.has a) (hb : p.has b) (hd : p.has d) (he : p.has e) : p.has m := by
  apply p.forceWatched n c a b d e m q parts _ ha hb hd he
  intro i w
  exact (markers i w).imp_right fun f => ⟨f,by simp⟩
end Position
end
end Relative.Packets.Middle
