import Relative.Inherit
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

namespace Relative.Saturation
open Finset
open scoped Classical
noncomputable section
variable {X : Type}

abbrev Frame (X : Type) := (X → Finset X) × Finset (Finset X)

def Covers (S : Finset (Finset X)) (R : X → Prop) :=
  ∀ x, R x → ∃ s ∈ S, x ∈ s

def Rank (L : Finset (Finset X)) (p : ℕ) (R : X → Prop) :=
  ∀ S ⊆ L, Covers S R → p ≤ S.card

def Valid (F : Frame X) : Prop :=
  (∀ x, x ∈ F.1 x) ∧ (∀ x y, y ∈ F.1 x → x ∈ F.1 y) ∧
  (∀ x, F.1 x ∈ F.2) ∧ Rank F.2 4 (fun _ => True)

def Saturated (F : Frame X) := Maximal Valid F

def sys (F : Frame X) (h : Valid F) : System X (Finset X) where
  f i x := x ∈ F.1 i
  g s x := s ∈ F.2 ∧ x ∈ s
  refl := h.1

def isolated [Fintype X] (F : Frame X) := univ.filter (fun x => F.1 x = {x})

theorem extend [Fintype X] (F : Frame X) (h : Valid F) : ∃ G : Frame X, F ≤ G ∧ Saturated G := by
  let s := univ.filter (fun G : Frame X => F ≤ G ∧ Valid G)
  obtain ⟨G,m,t⟩ := exists_maximal (show s.Nonempty from
    ⟨F,mem_filter.mpr ⟨mem_univ _,le_rfl,h⟩⟩)
  obtain ⟨le,v⟩ := (mem_filter.mp m).2
  exact ⟨G,le,v,fun _ ok more => t (mem_filter.mpr ⟨mem_univ _,le.trans more,ok⟩) more⟩

variable {F : Frame X}
theorem inherit {G : Frame X} (h : Valid F) (k : Valid G) (le : F ≤ G)
    (b : (sys G k).Bound 4) : (sys F h).Bound 4 :=
  System.inheritBound (sys F h) (sys G k) 4 (fun i _ m => le.1 i m) Sum.inr
    (fun _ _ t => ⟨le.2 t.1,t.2⟩) b

/-- An absent trace has a complementary cover by at most two members. -/
theorem missing (h : Saturated F) (a : Finset X) (n : a ∉ F.2) :
    ∃ S ⊆ F.2, S.card ≤ 2 ∧ Covers S (fun x => x ∉ a) := by
  have fail : ¬ Rank (insert a F.2) 4 (fun _ => True) := by
    intro r
    have k : Valid (F.1,insert a F.2) :=
      ⟨h.1.1,h.1.2.1,fun i => mem_insert_of_mem (h.1.2.2.1 i),r⟩
    exact n ((h.2 k ⟨le_rfl,subset_insert ..⟩).2 (mem_insert_self ..))
  unfold Rank at fail
  push Not at fail
  obtain ⟨S,m,t,k⟩ := fail
  have mem : a ∈ S := by
    by_contra e
    exact (Nat.not_le.mpr k) (h.1.2.2.2 S (by
      intro x hx
      exact (mem_insert.mp (m hx)).resolve_left (fun z => e (z ▸ hx))) t)
  refine ⟨S.erase a,?_,by have := card_erase_add_one mem;omega,?_⟩
  · intro x hx
    obtain ⟨u,v⟩ := mem_erase.mp hx
    exact (mem_insert.mp (m v)).resolve_left u
  · intro x d
    obtain ⟨b,u,v⟩ := t x trivial
    exact ⟨b,mem_erase.mpr ⟨fun z => d (z ▸ v),u⟩,v⟩

theorem memberIff (h : Saturated F) (a : Finset X) :
    a ∈ F.2 ↔ Rank F.2 3 (fun x => x ∉ a) := by
  constructor
  · intro m S sub cov
    have size := h.1.2.2.2 (insert a S) (insert_subset m sub) (by
      intro x _
      by_cases e : x ∈ a
      · exact ⟨a,mem_insert_self ..,e⟩
      obtain ⟨b,u,v⟩ := cov x e
      exact ⟨b,mem_insert_of_mem u,v⟩)
    have t := card_insert_le a S
    omega
  · intro r
    by_contra n
    obtain ⟨S,b,t,c⟩ := missing h _ n
    have := r _ b c
    omega

theorem down (h : Saturated F) {a b : Finset X} (m : a ∈ F.2) (s : b ⊆ a) : b ∈ F.2 :=
  (memberIff h b).mpr fun _ sub c =>
    (memberIff h a).mp m _ sub fun x t => c x (fun u => t (s u))

theorem edge (h : Saturated F) (u v : X)
    (a : insert v (F.1 u) ∈ F.2) (b : insert u (F.1 v) ∈ F.2) : v ∈ F.1 u := by
  by_cases d : u = v
  · subst v;exact h.1.1 _
  let f (x : X) := if x = u then insert v (F.1 u)
    else if x = v then insert u (F.1 v) else F.1 x
  have more (x y) : y ∈ f x ↔ y ∈ F.1 x ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    by_cases p : x = u
    · subst x;simp [f,d,or_comm]
    by_cases q : x = v
    · subst x;simp [f,p,or_comm]
    simp [f,p,q]
  have ok : Valid (f,F.2) := by
    refine ⟨fun x => (more x x).mpr (.inl (h.1.1 _)),?_,?_,h.1.2.2.2⟩
    · intro x y t
      rw [show (f,F.2).1 = f from rfl,more] at t ⊢
      exact t.elim (fun w => .inl (h.1.2.1 _ _ w))
        (fun w => .inr (w.elim (fun z => .inr z.symm) (fun z => .inl z.symm)))
    · intro x
      change f x ∈ F.2
      unfold f;split
      · exact a
      split
      · exact b
      · exact h.1.2.2.1 _
  exact (h.2 ok ⟨fun x _ t => (more x _).mpr (.inl t),le_rfl⟩).1 u
    ((more u v).mpr (.inr (.inl ⟨rfl,rfl⟩)))

variable [Fintype X]
theorem iso (x) (m : x ∈ isolated F) : F.1 x = {x} := (mem_filter.mp m).2

theorem separate (h : Saturated F) (s : Finset X) (m : s ∈ F.2) :
    (s ∩ isolated F).card ≤ 1 := by
  apply card_le_one.mpr
  intro x p y q
  obtain ⟨a,b⟩ := mem_inter.mp p
  obtain ⟨c,d⟩ := mem_inter.mp q
  have e := edge h x y (down h m (by rw [iso _ b];exact insert_subset c (singleton_subset_iff.mpr a)))
    (down h m (by rw [iso _ d];exact insert_subset a (singleton_subset_iff.mpr c)))
  rw [iso _ b] at e
  exact (mem_singleton.mp e).symm
end
end Relative.Saturation
