import Relative.FreeSound
namespace Relative.FreeFive
open Finset Bits
open scoped Classical
noncomputable section
variable {Y : Type} {g : Y → X → Prop} {a b : Node Y}

theorem slot {n : ℕ} {A : Finset (Fin n)} (h : A.card ≤ 1) : A ∈ slots n := by
  rcases Nat.eq_zero_or_pos A.card with z|p
  · simp [slots,card_eq_zero.mp z]
  obtain ⟨i,e⟩ := card_eq_one.mp (show A.card = 1 by omega)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,e.symm⟩)

theorem oneUpper (s : Safe g) (v : (table g).valid b) (one : b.2.card = 1) :
    ∃ z ∈ maxima, ∀ x, (table g).hor b x → upper z b.1 x := by
  obtain ⟨i,e⟩ := encode g v
  have ok := (fullSpec 20 i).mpr e.lt
  rw [← dominated, disj,← one] at ok
  have good := ok.resolve_left (unblocked g s e)
  rw [belowMax,anySpec] at good
  obtain ⟨z,m,f⟩ := good
  rw [invert e.lt,anySpec] at f
  refine ⟨z,m,?_⟩
  intro x h
  rcases h with r|r
  · exact .inl r
  right
  by_contra no
  exact f ⟨x,List.mem_finRange _,by rw [if_neg no]; exact (e.exterior x).mpr r⟩

theorem small (s : Safe g) (v : (table g).valid b) (one : b.2.card = 1)
    (w : weightOf b ≤ 2) (t : Finset C) (sub : t ⊆ (table g).free b)
    (wt : (O b).card + t.card ≤ weightOf b) : ∃ Q, good g b t Q := by
  obtain ⟨z,m,f⟩ := oneUpper s v one
  have a : b.1.card ≤ 1 := by unfold weightOf at w;omega
  have le : t.card ≤ 1 := by
    have e : b.1.card ≤ (O b).card := by
      apply Nat.le_of_not_gt
      intro gt
      have h : (O b).card = 0 := by omega
      obtain ⟨i,k⟩ := card_pos.mp (show 0 < b.1.card by omega)
      exact (card_pos.mpr (show (O b).Nonempty from ⟨_,mem_image_of_mem col k⟩)).ne' h
    unfold weightOf at wt
    omega
  obtain ⟨c,sz,r,keep⟩ := receivers z m _ (slot a) _ (slot le) (low g v)
    (fun _ h d => (mem_sdiff.mp (sub h)).2 (mem_union_left _ d))
    (fun x h => f x (by
      by_contra no
      exact (mem_sdiff.mp (sub h)).2 (mem_union_right _
        (by simp only [Table.need,mem_filter]; exact ⟨mem_univ _,x,rfl,no⟩))))
  refine ⟨insert c (O b ∪ t),fun _ u => mem_insert_of_mem (mem_union_left _ u),
    fun _ u => mem_insert_of_mem (mem_union_right _ u),?_,?_⟩
  · unfold weightOf
    rw [one]
    exact sz
  intro _ _
  refine ⟨?_,keep⟩
  unfold guard at *
  exact ⟨r.1.imp_right fun d => d.imp (mt (f 2))
    (fun e => e.imp_right (fun l => l.imp (fun h => ⟨h.1,mt (f 0) h.2⟩)
      (fun h => ⟨h.1,mt (f 1) h.2⟩))),
    r.2.imp_right (fun d => d.imp_right (fun p =>
      ⟨p.1.imp_left (mt (f 9)),p.2.imp_left (mt (f 10))⟩))⟩

theorem filled (s : Safe g) (v : (table g).valid b) (t : Finset C)
    (sub : t ⊆ (table g).free b) (wt : (O b).card + t.card ≤ weightOf b) :
    good g b t (fill g b t) := by
  have ex : ∃ Q, good g b t Q := by
    by_cases p : b.2.card = 1 ∧ weightOf b ≤ 2
    · exact small s v p.1 p.2 t sub wt
    obtain ⟨Q,h,_,w⟩ := exists_subsuperset_card_eq (subset_univ _)
      ((card_union_le ..).trans wt) (show weightOf b ≤ (univ : Finset C).card from
        Nat.le_of_lt (show weightOf b < Fintype.card C from v.1) |>.trans_eq card_univ.symm)
    exact ⟨Q,subset_union_left.trans h,subset_union_right.trans h,w,fun a b => (p ⟨a,b⟩).elim⟩
  unfold fill
  rw [dif_pos ex]
  exact ex.choose_spec
end
end Relative.FreeFive
