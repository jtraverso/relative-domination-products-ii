import Relative.ThreeColors
namespace Relative.Three
open Finset Saturation Absorb
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : Frame X} {x : X}

def Target (F : Frame X) (U : Finset X) :=
  ∀ D : Stock X (Finset X), (∀ v ∈ D.R, ∀ y ∈ U, (∃ i ∈ D.A v, y ∈ F.1 i) ∨
    (∃ s ∈ D.B v, s ∈ F.2 ∧ y ∈ s) ∨ ∃ u, D.J.Adj v u ∧ y ∈ D.A u) →
    3 * gamma (closed D.J) D.R ≤ D.cost

/-- Pay the isolated color from exactly those occurrences that reach x. -/
theorem separateTail (h : Saturated F) (ok : Target F (T F x)) :
    (sys F h.1).Bound 4 := by
  intro D cov
  letI := D.fin
  let red (v : D.H) := (D.A v).filter (fun i => x ∈ F.1 i)
  let ext (v : D.H) := (D.B v).filter (fun s => x ∈ s)
  let A (v : D.H) := D.A v \ red v
  let B (v : D.H) := D.B v \ ext v
  let E := univ.filter fun v => (red v).Nonempty ∨ (ext v).Nonempty
  let W : Stock X (Finset X) := ⟨D.H,D.fin,D.J,D.R,A,B⟩
  have pay : gamma (closed D.J) D.R ≤ E.card := by
    apply gamma_le
    intro v t
    rcases cov v t x with ⟨i,a,s⟩|⟨z,a,b⟩|⟨u,e,m⟩
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,.inl ⟨i,mem_filter.mpr ⟨a,s⟩⟩⟩,self _ _⟩
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,.inr ⟨z,mem_filter.mpr ⟨a,b.2⟩⟩⟩,self _ _⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,.inl ⟨x,mem_filter.mpr ⟨m,h.1.1 _⟩⟩⟩,.inr (D.J.symm e)⟩
  have rem := ok W (by
    intro v t y m
    have no {s} (b : s ∈ F.2) (d : y ∈ s) (a : x ∈ s) : False :=
      disjoint_left.mp (avoids h b a) d m
    rcases cov v t y with ⟨i,a,s⟩|⟨z,a,b⟩|⟨u,e,d⟩
    · exact .inl ⟨i,mem_sdiff.mpr ⟨a,fun l =>
        no (h.1.2.2.1 _) s (mem_filter.mp l).2⟩,s⟩
    · exact .inr (.inl ⟨z,mem_sdiff.mpr ⟨a,fun l =>
        no b.1 b.2 (mem_filter.mp l).2⟩,b⟩)
    exact .inr (.inr ⟨u,e,mem_sdiff.mpr ⟨d,fun l =>
      no (h.1.2.2.1 _) (h.1.1 _) (mem_filter.mp l).2⟩⟩))
  have localCost (v) : (A v).card + (B v).card + (if v ∈ E then 1 else 0) ≤
      (D.A v).card + (D.B v).card := by
    have t : (A v).card + (red v).card = (D.A v).card :=
      card_sdiff_add_card_eq_card (filter_subset ..)
    have d : (B v).card + (ext v).card = (D.B v).card :=
      card_sdiff_add_card_eq_card (filter_subset ..)
    split
    next g =>
      rcases (mem_filter.mp g).2 with p|p <;> have := card_pos.mpr p <;> omega
    omega
  have total := monoSum (s := univ) fun v _ => localCost v
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter] at total
  simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] at total
  change W.cost + E.card ≤ D.cost at total
  change 3 * gamma (closed D.J) D.R ≤ W.cost at rem
  omega

theorem transfer (h : Saturated F) (r : Rank F.2 3 (fun y => y ∈ T F x))
    {c} (p : Pattern F (T F x) c) : (sys F h.1).Bound 4 :=
  separateTail (x := x) h (fun D => bound D h.1 p r)
end
end Relative.Three
