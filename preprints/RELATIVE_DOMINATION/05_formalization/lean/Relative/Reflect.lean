import Relative.Reserve

namespace Relative.Chip
open Bits Finset
open scoped Classical
noncomputable section
variable {m : ℕ} (P : Config m)

def chosenSig (a : Node m) : Sig :=
  if h : ∃ d ∈ P.data, Fits P a d then h.choose else ⟨0,0,0,0,0⟩

def table := (sys P).library P.color (fun a _ => (chosenSig P a).c) (fill P)

theorem needs (a : Node m) : (table P).need a = Need P a := by
  ext c
  simp only [Table.need,Need,mem_filter]
  rfl

theorem frees (a : Node m) : (table P).free a = Free P a := by
  rw [Table.free,needs]
  rfl

theorem defects (a : Node m) : (table P).exceptional a ↔ Defect P a := by
  rw [Table.exceptional,frees]
  rfl

theorem signature (v : violation P = 0) {a : Node m} (va : (table P).valid a)
    (ex : (table P).exceptional a) :
    chosenSig P a ∈ P.data ∧ Fits P a (chosenSig P a) := by
  have h := (soundTypes P v va ((defects P a).mp ex)).2
  rw [chosenSig,dif_pos h]; exact h.choose_spec

theorem certified (v : violation P = 0) (p : Compatible P) (g : Guard P)
    (pay : over P = 0) : (table P).Pass := by
  constructor
  · intro a va ex; rw [frees]; exact (soundTypes P v va ((defects P a).mp ex)).1
  · intro a va ex N h
    obtain ⟨_,_,_,_,_,o,f⟩ := signature P v va ex
    have sub := h.1
    rw [needs] at sub
    exact ⟨o,sub f⟩
  · intro a b ha hb ea eb edge uv vu
    obtain ⟨u,ao,af,ar,ah,_⟩ := signature P v ha ea
    obtain ⟨w,bo,bf,br,bh,_⟩ := signature P v hb eb
    rw [frees] at uv vu
    rw [frees,frees]
    change ∀ c ∈ O P a, c ∉ Free P b at uv
    change ∀ c ∈ O P b, c ∉ Free P a at vu
    rw [ao,bf] at uv
    rw [bo,af] at vu
    rw [af,bf]
    rcases p _ u _ w uv vu with h|⟨t,r⟩
    · exact h
    rcases edge.2.2.2.2 with ⟨x,mx,f⟩|⟨x,mx,f⟩
    · exact (f (ah _ (r (br mx)))).elim
    · exact (f (bh _ (t (ar mx)))).elim
  · intro b vb t tb wt
    rw [frees] at tb
    refine ⟨fun _ h => mem_union_left _ (mem_union_left _ h),
      fun _ h => mem_union_left _ (mem_union_right _ h),enough P pay vb _ tb wt,?_⟩
    intro c outside
    by_cases live : ∃ a, (table P).pool b t c a
    · right
      have no : ¬ Risk P b t c := fun z =>
        outside (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z⟩))
      obtain ⟨a,ha,ea,edge,avoid,off,_,_,_,pick⟩ := live
      obtain ⟨d,ao,af,ar,ah,_⟩ := signature P v ha ea
      rw [frees] at avoid
      have aux : ¬ (∀ x ∈ S 11 P.guard, P.color x = c → H P b x) := by
        intro l
        apply no
        refine ⟨l,chosenSig P a,d,pick,?_,?_,?_⟩
        · intro z m
          rw [← ao,← af]
          exact ⟨fun h => off _ h m,fun h => avoid _ h
            (mem_union_left _ (mem_union_right _ m))⟩
        · rw [← af]
          exact fun z f m => avoid _ f (mem_union_left _ (mem_union_left _ m))
        · rintro ⟨sub,cover⟩
          rcases edge.2.2.2.2 with ⟨x,mx,f⟩|⟨x,mx,f⟩
          · exact f (ah _ (sub mx))
          · exact f (cover _ (ar mx))
      push Not at aux
      obtain ⟨x,mx,l,f⟩ := aux
      refine ⟨x,l,f,?_⟩
      rintro u ⟨hu,eu,_,_,_,_,_,_,s⟩ r
      obtain ⟨h,_,_,t',_⟩ := signature P v hu eu
      exact g _ h _ (t' r) (l.trans s.symm) mx
    · exact .inl live

def Supports (xs : List ℕ) :=
  ∀ w ∈ Input.baseList ++ xs,
    (∃ i : X, ∀ x : X, w.testBit x.val = true → (baseR i).testBit x.val = true) ∨
    (∃ j, ∀ x : X, w.testBit x.val = true → (P.ext j).testBit x.val = true)

theorem proveBound (xs : List ℕ) (support : Supports P xs) (pass : (table P).Pass) :
    (Input.system xs).Bound 5 := by
  have ok : (sys P).Bound 5 := fun D h =>
    (sys P).universal P.color (fun a _ => (chosenSig P a).c) (fill P) pass D h
  have map (w : ℕ) : ∃ z : X ⊕ Fin m, ∀ x, (Input.system xs).g w x →
      Sum.elim (sys P).f (sys P).g z x := by
    by_cases h : w ∈ Input.baseList ++ xs
    · rcases support w h with ⟨i,t⟩|⟨j,t⟩
      · exact ⟨.inl i,fun x f => t x f.2⟩
      · exact ⟨.inr j,fun x f => t x f.2⟩
    · exact ⟨.inl 0,fun _ f => (h f.1).elim⟩
  choose f hf using map
  exact System.inheritBound (Input.system xs) (sys P) _ (fun _ _ t => t) f hf ok
end
end Relative.Chip
