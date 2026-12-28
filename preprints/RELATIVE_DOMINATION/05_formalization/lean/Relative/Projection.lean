import Relative.Repair
namespace Relative
open Finset
open scoped Classical

variable {H C : Type*} [DecidableEq C]

/-- Local data at actual columns. Q is fixed at every nondeficient column. -/
structure Plan (H C : Type*) [DecidableEq C] where
  E : H → H → Prop
  symm : ∀ v w, E v w → E w v
  irr : ∀ v, ¬ E v v
  R : Finset H
  B : Finset H
  O : H → Finset C
  T : H → Finset C
  Q : H → Finset C
  s : H → C
  cost : H → ℕ
  good : ∀ v, v ∉ B → O v ⊆ Q v ∧ (Q v).card ≤ cost v
  need : ∀ v ∈ R, v ∉ B → T v ⊆ Q v
  disjoint : ∀ v ∈ B, ∀ c ∈ O v, c ∉ T v
  deficit : ∀ v ∈ B, (O v).card + (T v).card ≤ cost v + 1
  sacrifice : ∀ v ∈ B, s v ∈ O v ∧ ∃ u, E v u ∧ s v ∈ O u
  visible : ∀ v ∈ R, ∀ c, c ∈ T v ∨ c ∈ O v ∨ ∃ u, E v u ∧ c ∈ O u
  overlap : ∀ v ∈ B, ∀ u ∈ B, E v u → 1 < (T v ∩ T u).card

namespace Plan
variable (A : Plan H C)
def lost (v : H) (c : C) : Prop :=
  v ∈ A.B ∧ A.s v = c ∧
    ¬ ∃ t ∈ A.T v, ∃ w, A.E v w ∧ w ∉ A.B ∧ t ∈ A.Q w

def protectedAt (v : H) (c : C) :=
  ∃ u, A.E v u ∧ c ∈ A.O u ∧ ¬ A.lost u c

/-- The left-hand alternative provides a retained donor. The other alternative
identifies a missing row and guarantees a vertical supplier outside the pool. -/
theorem receiver {X : Type*} (Row : H → X → Prop) (hor : H → X → Prop)
    (color : X → C) (supply : ∀ v ∈ A.R, ∀ x, ¬ hor v x →
      ∃ u, A.E v u ∧ Row u x) (present : ∀ u x, Row u x → color x ∈ A.O u)
    (v : H) (hv : v ∈ A.R) (nb : v ∉ A.B) (c : C) (nq : c ∉ A.Q v)
    (pool : H → Prop)
    (contains : ∀ u, A.E v u → c ∈ A.O u → A.lost u c → pool u)
    (test : (¬ ∃ u, pool u) ∨
      ∃ x, color x = c ∧ ¬ hor v x ∧ ∀ u, pool u → ¬ Row u x) :
    A.protectedAt v c := by
  rcases test with empty|⟨x,hx,miss,gap⟩
  · rcases A.visible v hv c with h|h|⟨u,e,b⟩
    · exact (nq (A.need v hv nb h)).elim
    · exact (nq ((A.good v nb).1 h)).elim
    · exact ⟨u,e,b,fun d => empty ⟨u,contains u e b d⟩⟩
  · obtain ⟨u,e,h⟩ := supply v hv x miss
    have b := hx ▸ present u x h
    exact ⟨u,e,b,fun d => gap u (contains u e b d) h⟩

noncomputable def linked : Finset H := A.B.filter (fun v => ∃ u ∈ A.B, A.E v u)
theorem edge (v) (hv : v ∈ A.B) (u) (hu : u ∈ A.B) (e : A.E v u) : v ∈ A.linked :=
  mem_filter.mpr ⟨hv,u,hu,e⟩

/-- Every unprotected loss would have to be an isolated sacrifice. -/
theorem project [Fintype H] [Fintype C] [Nonempty C]
    (guard : ∀ v ∈ A.R, v ∉ A.B → ∀ c, c ∉ A.Q v → A.protectedAt v c) :
    Fintype.card C * gamma (fun u v => u = v ∨ A.E u v) A.R ≤ ∑ v, A.cost v := by
  have sub : A.linked ⊆ A.B := filter_subset ..
  have nb (v) (h : v ∈ A.linked) : ∃ u ∈ A.linked, A.E v u := by
    obtain ⟨b,u,t,e⟩ := mem_filter.mp h
    exact ⟨u,A.edge u t v b (A.symm _ _ e),e⟩
  obtain ⟨f,ok⟩ := omissions A.E A.symm A.irr A.linked A.T nb
    (fun v h u k => A.overlap v (sub h) u (sub k))
  let P (v : H) (c : C) := c ∈ A.T v ∧ ∃ u, A.E v u ∧ u ∉ A.B ∧ c ∈ A.Q u
  let drop (v : H) := if v ∈ A.linked then f v else
    if h : ∃ c, P v c then h.choose else A.s v
  let L (v : H) := if v ∈ A.B then (A.O v ∪ A.T v).erase (drop v) else A.Q v
  have good (v) (b : v ∉ A.B) : L v = A.Q v := if_neg b
  have retained (v) (b : v ∈ A.B) (c) (m : c ∈ A.O v ∪ A.T v) (e : c ≠ drop v) :
      c ∈ L v := by simp only [L,if_pos b];exact mem_erase.mpr ⟨e,m⟩
  have member (v) (b : v ∈ A.B) : drop v ∈ A.O v ∪ A.T v := by
    unfold drop
    split
    next h => exact mem_union_right _ (ok v h).1
    split
    next h => exact mem_union_right _ h.choose_spec.1
    exact mem_union_left _ (A.sacrifice v b).1
  have budget (v : H) : (L v).card ≤ A.cost v := by
    by_cases b : v ∈ A.B
    · have rem := card_erase_add_one (member v b)
      have ub := card_union_le (A.O v) (A.T v)
      have d := A.deficit v b
      simp only [L,if_pos b]
      omega
    · rw [good v b]; exact (A.good v b).2
  have repair (v) (b : v ∈ A.B) : ∃ u, A.E v u ∧ drop v ∈ L u := by
    by_cases q : v ∈ A.linked
    · obtain ⟨_,u,hu,e,t,d⟩ := ok v q
      have dv : drop v = f v := if_pos q
      have du : drop u = f u := if_pos hu
      rw [dv]
      exact ⟨u,e,retained u (sub hu) _ (mem_union_right _ t) (by rw [du];exact d)⟩
    · have alt : (∃ u, A.E v u ∧ u ∉ A.B ∧ drop v ∈ A.Q u) := by
        simp only [drop,if_neg q]
        split
        next h => exact h.choose_spec.2
        obtain ⟨u,e,t⟩ := (A.sacrifice v b).2
        have g : u ∉ A.B := fun hu => q (A.edge v b u hu e)
        exact ⟨u,e,g,(A.good u g).1 t⟩
      obtain ⟨u,e,g,t⟩ := alt
      exact ⟨u,e,by rw [good u g];exact t⟩
  -- A dropped occupied color must be a sacrifice, since T excludes O.
  have keep (v) (c) (o : c ∈ A.O v) (safe : ¬ A.lost v c) : c ∈ L v := by
    by_cases b : v ∈ A.B
    · by_cases t : c ∈ A.T v
      · exact (A.disjoint v b c o t).elim
      apply retained v b _ (mem_union_left _ o)
      unfold drop
      split
      next h => exact fun e => t (e.symm ▸ (ok v h).1)
      split
      next h => exact fun e => t (e.symm ▸ h.choose_spec.1)
      next h => exact fun e => safe ⟨b,e.symm,h⟩
    · rw [good v b]; exact (A.good v b).1 o
  refine (countPalettes A.R L ?_).trans (monoSum fun v _ => budget v)
  intro c v hr
  by_cases b : v ∈ A.B
  · by_cases m : c ∈ A.O v ∪ A.T v
    · by_cases e : c = drop v
      · obtain ⟨u,j,z⟩ := repair v b
        exact ⟨u,e.symm ▸ z,.inr (A.symm _ _ j)⟩
      · exact ⟨v,retained v b c m e,.inl rfl⟩
    · rcases A.visible v hr c with t|t|⟨u,j,z⟩
      · exact (m (mem_union_right _ t)).elim
      · exact (m (mem_union_left _ t)).elim
      have shown : c ∈ L u := by
        by_cases hu : u ∈ A.B
        · have l := A.edge u hu v b (A.symm _ _ j)
          have d : drop u = f u := if_pos l
          exact retained u hu c (mem_union_left _ z) (by
            rw [d];intro e;subst c;exact A.disjoint u hu _ z (ok u l).1)
        · rw [good u hu];exact (A.good u hu).1 z
      exact ⟨u,shown,.inr (A.symm _ _ j)⟩
  · by_cases t : c ∈ A.Q v
    · exact ⟨v,by rw [good v b];exact t,.inl rfl⟩
    · obtain ⟨u,j,z,f'⟩ := guard v hr b c t
      exact ⟨u,keep u c z f',.inr (A.symm _ _ j)⟩
end Plan
end Relative
