import Relative.BinaryRepair

namespace Relative.DoubleStar
open Finset
open scoped Classical
noncomputable section
variable {H C : Type} [Fintype H] [Fintype C] [DecidableEq C]
variable {J : SimpleGraph H} {R : Finset H} {P : H → Finset C}

/-- A leaf gives up the same color at every center claiming it. The two
possible returns at a shared leaf agree as an unordered pair. -/
structure Exchange (J : SimpleGraph H) (R : Finset H) (P : H → Finset C) where
  bad : Finset H
  x : H → C
  y : H → C
  b : H → C
  left : H → H
  right : H → H
  adj : ∀ v ∈ bad, J.Adj v (left v) ∧ J.Adj v (right v) ∧ left v ≠ right v
  pay : ∀ v ∈ bad, x v ∈ P v
  ticket : ∀ v ∈ bad, ∀ u ∈ ({left v,right v} : Finset H), u ∉ bad ∧ y v ∈ P u
  agree : ∀ v ∈ bad, ∀ w ∈ bad, ∀ u ∈ ({left v,right v} : Finset H),
    u ∈ ({left w,right w} : Finset H) → x w = x v ∧ b w = b v
  stable : ∀ v ∈ R, ∀ k, (v ∈ bad → k ≠ b v) →
    (k ∈ P v ∨ ∃ u, J.Adj v u ∧ k ∈ P u ∧ (u ∈ bad → k ≠ x u) ∧
      ∀ w ∈ bad, u ∈ ({left w,right w} : Finset H) → k ≠ y w)

variable (e : Exchange J R P)
def leaves (v : H) : Finset H := {e.left v,e.right v}

theorem repair (e : Exchange J R P) :
    Fintype.card C * gamma (closed J) R ≤ ∑ v, (P v).card := by
  let G : SimpleGraph H := graphOf (fun v w => ¬ Disjoint (leaves e v) (leaves e w))
    (fun _ _ h d => h d.symm)
  obtain ⟨I,s,ind,dom⟩ := Binary.independent G e.bad
  let used u := ∃ w ∈ I, u ∈ leaves e w
  have uniq {v w u} (a : v ∈ I) (d : w ∈ I) (i : u ∈ leaves e v) (j : u ∈ leaves e w) :
      v = w := by
    by_contra h
    exact ind _ a _ d ⟨h,not_disjoint_iff.mpr ⟨_,i,j⟩⟩
  have free {v} (a : v ∈ e.bad) : ¬ used v := by
    rintro ⟨w,t,i⟩
    exact (e.ticket _ (s t) v i).1 a
  let replace (u : H) (a b : C) := insert b ((P u).erase a)
  let give w u := if u = e.left w then e.x w else e.b w
  let L (u) := if t : used u then replace u (e.y t.choose) (give t.choose u) else P u
  let get v := ∃ u, J.Adj v u ∧ u ∉ e.bad ∧ e.b v ∈ L u
  let Q v := if v ∈ I then replace v (e.x v) (e.y v)
    else if v ∈ e.bad ∧ ¬ get v then replace v (e.x v) (e.b v) else L v
  have ordinary u (a : u ∉ e.bad) : Q u = L u :=
    by simp [Q,show u ∉ I from fun t => a (s t),a]
  have leaf {u v} (d : v ∈ I) (i : u ∈ leaves e v) :
      Q u = replace u (e.y v) (give v u) := by
    rw [ordinary _ (e.ticket _ (s d) _ i).1]
    have t : used u := ⟨v,d,i⟩
    unfold L
    rw [dif_pos t,uniq t.choose_spec.1 d t.choose_spec.2 i]
  have price u a b (p : a ∈ P u) : (replace u a b).card ≤ (P u).card :=
    (card_insert_le ..).trans_eq (card_erase_add_one p)
  have paid v : (Q v).card ≤ (P v).card := by
    unfold Q
    split
    next a => exact price _ _ _ (e.pay _ (s a))
    split
    next a => exact price _ _ _ (e.pay _ a.1)
    unfold L
    split
    next t => exact price _ _ _ (e.ticket _ (s t.choose_spec.1) _ t.choose_spec.2).2
    exact le_rfl
  have witness v (a : v ∈ e.bad) :
      ∃ w ∈ I, ∃ u ∈ leaves e v, u ∈ leaves e w := by
    obtain ⟨w,d,q⟩ := dom v a
    refine ⟨w,d,?_⟩
    rcases q with rfl|q
    · exact ⟨e.left w,mem_insert_self ..,mem_insert_self ..⟩
    exact not_disjoint_iff.mp (fun e => q.2 e.symm)
  have link v (a : v ∈ e.bad) u (i : u ∈ leaves e v) : J.Adj v u := by
    simp only [leaves,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact (e.adj _ a).1
    exact (e.adj _ a).2.1
  have returnX v (a : v ∈ e.bad) (d : v ∈ I ∨ ¬ get v) :
      ∃ u, e.x v ∈ Q u ∧ closed J u v := by
    rcases d with m|z
    · refine ⟨e.left v,?_,.inr (J.symm (e.adj v a).1)⟩
      rw [leaf m (show e.left v ∈ leaves e v by simp [leaves])]
      simp [give,replace]
    obtain ⟨w,t,u,i,j⟩ := witness _ a
    refine ⟨u,?_,.inr (J.symm (link _ a _ i))⟩
    rw [leaf t j]
    obtain ⟨f,g⟩ := e.agree v a w (s t) u i j
    have l : u = e.left w := by
      by_contra n
      apply z
      refine ⟨u,link _ a _ i,(e.ticket _ a _ i).1,?_⟩
      rw [← ordinary _ (e.ticket _ a _ i).1,leaf t j]
      simp [replace,give,n,g]
    simp [replace,give,l,f]
  apply (countPalettes R Q ?_).trans (monoSum fun v _ => paid v)
  intro k v a
  by_cases t : v ∈ e.bad ∧ k = e.b v
  · obtain ⟨m,rfl⟩ := t
    by_cases d : v ∈ I
    · refine ⟨e.right v,?_,.inr (J.symm (e.adj v m).2.1)⟩
      rw [leaf d (show e.right v ∈ leaves e v by simp [leaves])]
      simp [give,replace,(e.adj _ m).2.2.symm]
    by_cases g : get v
    · obtain ⟨u,j,u',p⟩ := g
      exact ⟨u,by rwa [ordinary _ u'],.inr (J.symm j)⟩
    exact ⟨v,by simp [Q,d,m,g,replace],self _ _⟩
  rcases e.stable v a _ (not_and.mp t) with p|⟨u,j,p,n,h⟩
  · by_cases b : v ∈ e.bad ∧ k = e.x v ∧ (v ∈ I ∨ ¬ get v)
    · obtain ⟨m,rfl,d⟩ := b
      exact returnX v m d
    by_cases r : used v
    · obtain ⟨w,d,i⟩ := r
      by_cases f : k = e.y w
      · exact ⟨w,by simp [Q,d,replace,f],.inr (link _ (s d) _ i)⟩
      exact ⟨v,by rw [leaf d i];simp [replace,f,p],self _ _⟩
    refine ⟨v,?_,self _ _⟩
    unfold Q
    split
    next d => exact mem_insert_of_mem (mem_erase.mpr ⟨fun q => b ⟨s d,q,.inl d⟩,p⟩)
    split
    next d => exact mem_insert_of_mem (mem_erase.mpr ⟨fun q => b ⟨d.1,q,.inr d.2⟩,p⟩)
    rwa [show L v = P v from dif_neg r]
  refine ⟨u,?_,.inr (J.symm j)⟩
  unfold Q
  split
  next d => exact mem_insert_of_mem (mem_erase.mpr ⟨n (s d),p⟩)
  split
  next d => exact mem_insert_of_mem (mem_erase.mpr ⟨n d.1,p⟩)
  unfold L
  split
  next r => exact mem_insert_of_mem (mem_erase.mpr ⟨h _ (s r.choose_spec.1) r.choose_spec.2,p⟩)
  exact p
end
end Relative.DoubleStar
