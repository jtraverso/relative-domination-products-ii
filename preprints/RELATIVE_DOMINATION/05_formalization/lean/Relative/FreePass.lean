import Relative.FreeDonor
namespace Relative.FreeFive
open Finset
open scoped Classical
noncomputable section
variable {Y : Type} {g : Y → X → Prop} {a b : Node Y} {t : Finset C} {c : C}

theorem noExt (empty : b.2.card = 0) (p : O b ⊆ fill g b t) (d : c ∉ fill g b t)
    (x : X)
    (only : ∀ j : X, j.val < 9 → (base j).testBit x.val = true → col j = c)
    (v : (table g).valid b) : ¬ (table g).hor b x := by
  rintro (⟨j,m,h⟩|⟨j,m,_⟩)
  · exact d (p ((only j (low g v j m) h) ▸ present m))
  simp [card_eq_zero.mp empty] at m

theorem receiver (s : Safe g) (v : (table g).valid b) (t : Finset C)
    (sub : t ⊆ (table g).free b) (wt : (O b).card + t.card ≤ weightOf b) :
    O b ⊆ fill g b t ∧ t ⊆ fill g b t ∧ (fill g b t).card ≤ weightOf b ∧
    ∀ c, c ∉ fill g b t → (¬ ∃ a, (table g).pool b t c a) ∨
      ∃ x, col x = c ∧ ¬ (table g).hor b x ∧ ∀ a, (table g).pool b t c a → x ∉ a.1 := by
  have pay := filled s v t sub wt
  refine ⟨pay.1,pay.2.1,pay.2.2.1.le,?_⟩
  intro c out
  by_cases live : ∃ a, (table g).pool b t c a
  · right
    obtain ⟨a,u⟩ := live
    have l := room s u out
    have k := (sound g s u.1).2 u.2.1
    have w := k.2.1
    have e := k.1
    have p : weightOf a + b.2.card < 5 := u.2.2.1.1
    have d := pay.2.2.1
    have le : weightOf b ≤ 2 := by omega
    have g0 (nz : b.2.card ≠ 0) := (pay.2.2.2 (by omega) le).1
    by_cases z : c = 0
    · subst c
      have nz2 : ∀ j, (table g).pool b t 0 j → (2:X) ∉ j.1 := by
        intro j h
        rcases zeroDonor s h with ⟨q,_⟩|⟨q,_⟩ <;> rw [q] <;> decide
      by_cases y : b.2.card = 0
      · exact ⟨2,rfl,noExt y pay.1 out 2 (by decide +kernel) v,nz2⟩
      rcases (g0 y).1 with h|h|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
      · exact (out h).elim
      · exact ⟨2,rfl,h,nz2⟩
      · rcases zeroDonor s u with ⟨_,f⟩|⟨_,f⟩
        · exact (f h).elim
        exact (f j).elim
      · refine ⟨0,rfl,j,?_⟩
        intro a q
        rcases zeroDonor s q with ⟨_,f⟩|⟨eq,_⟩
        · exact (f h).elim
        rw [eq];decide
      · refine ⟨1,rfl,j,?_⟩
        intro a q
        rcases zeroDonor s q with ⟨eq,_⟩|⟨_,f⟩
        · rw [eq];decide
        exact (f h).elim
    obtain ⟨d3,d4,which⟩ := twinDonor s u out z
    have high (nz : b.2.card ≠ 0) := ((g0 nz).2.resolve_left d3).resolve_left d4
    rcases which with rfl|rfl
    · refine ⟨9,rfl,?_,fun _ h => (forbidden h.1).1⟩
      by_cases y : b.2.card = 0
      · exact noExt y pay.1 out 9 (by decide +kernel) v
      intro h
      have two := (high y).1.resolve_left (not_not.mpr h)
      rcases tightDonor s u out z (by omega) two pay with ⟨bad,_⟩|⟨bad,_⟩ <;> contradiction
    · refine ⟨10,rfl,?_,fun _ h => (forbidden h.1).2⟩
      by_cases y : b.2.card = 0
      · exact noExt y pay.1 out 10 (by decide +kernel) v
      intro h
      obtain ⟨two,m,n⟩ := (high y).2.resolve_left (not_not.mpr h)
      rcases tightDonor s u out z (by omega) two pay with ⟨_,bad⟩|⟨_,bad⟩
      · exact bad m
      exact bad n
  exact .inl live

theorem pass (s : Safe g) : (table g).Pass := by
  constructor
  · exact fun _ v _ => (sound g s v).1
  · exact fun _ v e n h => choice ((sound g s v).2 e) n h
  · exact fun _ _ va vb ea eb => pair ((sound g s va).2 ea) ((sound g s vb).2 eb)
  · exact fun _ v => receiver s v

theorem bound (s : Safe g) : (sys g).Bound 5 :=
  fun _ h => (sys g).universal col pick (fill g) (pass s) _ h
end
end Relative.FreeFive
