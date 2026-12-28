import Relative.FourPass
namespace Relative.Four
open Finset SimpleGraph
variable {Y : Type} (g : Y → X → Prop)

def Lower (p : ℕ) (R : X → Prop) : Prop :=
  ∀ E : Finset Y, ∀ l : List ℕ, (∀ a ∈ l, a ∈ real) → E.card + l.length < p →
    ∃ x : X, R x ∧ ¬ (∃ j ∈ E, g j x) ∧ ¬ (∃ a ∈ l, a.testBit x.val = true)

def replace (a : ℕ) : ℕ :=
  if a ∈ real then a else
    if a = 260 then 228 else if a = 264 ∨ a = 272 then 24 else
    if a = 288 then 39 else if a = 320 then 71 else 132

theorem replacement : ∀ a ∈ K, replace a ∈ real ∧
    ∀ x : X, x ≠ 8 → a.testBit x.val = true → (replace a).testBit x.val = true :=
  by decide +kernel

theorem auxiliary : ∀ a ∈ K, a ∉ real →
    ∃ i : X, 2 ≤ i.val ∧ i.val < 8 ∧
      ∀ x : X, x ≠ 8 → x ≠ i → ¬ a.testBit x.val = true := by decide +kernel

theorem bridge (rank : Lower g 4 (fun _ => True))
    (crit : ∀ i : X, 2 ≤ i.val → i.val < 8 → Lower g 3 (fun x => x ≠ 8 ∧ x ≠ i)) :
    Safe g := by
  intro E l included small
  by_cases old : ∀ a ∈ l, a ∈ real
  · obtain ⟨x,_,t,u⟩ := rank E l old small
    exact ⟨x,t,u⟩
  push Not at old
  obtain ⟨a,m,n⟩ := old
  obtain ⟨i,lo,hi,miss⟩ := auxiliary _ (included _ m) n
  have recode : ∀ b ∈ (l.erase a).map replace, b ∈ real := by
    intro b h
    obtain ⟨c,t,rfl⟩ := List.mem_map.mp h
    exact (replacement _ (included _ (List.mem_of_mem_erase t))).1
  have short : E.card + ((l.erase a).map replace).length < 3 := by
    rw [List.length_map,List.length_erase_of_mem m]
    have f := List.length_pos_of_mem m
    omega
  obtain ⟨x,⟨p,q⟩,u,v⟩ := crit i lo hi E _ recode short
  refine ⟨x,u,?_⟩
  rintro ⟨b,t,e⟩
  by_cases eq : b = a
  · exact miss x p q (eq ▸ e)
  have k : b ∈ l.erase a := (List.mem_erase_of_ne eq).mpr t
  exact v ⟨replace b,List.mem_map.mpr ⟨b,k,rfl⟩,(replacement _ (included b t)).2 x p e⟩

theorem rankLower : Rank g ↔ Lower g 4 (fun _ => True) := by
  unfold Rank Lower
  simp

theorem safeLight (s : Safe g) : Light g := by
  constructor
  · exact fun E l ok h => s E l (fun x m => List.mem_append_left _ (ok x m)) h
  intro j
  classical
  constructor
  · rintro ⟨p,q,r⟩
    obtain ⟨x,n,t⟩ := s {j} [71,384] (by decide +kernel) (by simp)
    have loc : ∀ y : X, (¬ ∃ a ∈ ([71,384] : List ℕ), a.testBit y.val = true) →
        y = 3 ∨ y = 4 ∨ y = 5 := by decide +kernel
    rcases loc x t with rfl|rfl|rfl
    · exact n ⟨j,mem_singleton_self _,p⟩
    · exact n ⟨j,mem_singleton_self _,q⟩
    · exact n ⟨j,mem_singleton_self _,r⟩
  · rintro ⟨p,q,r,u⟩
    obtain ⟨x,n,t⟩ := s {j} [39,320] (by decide +kernel) (by simp)
    have loc : ∀ y : X, (¬ ∃ a ∈ ([39,320] : List ℕ), a.testBit y.val = true) →
        y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 7 := by decide +kernel
    rcases loc x t with rfl|rfl|rfl|rfl
    · exact n ⟨j,mem_singleton_self _,p⟩
    · exact n ⟨j,mem_singleton_self _,q⟩
    · exact n ⟨j,mem_singleton_self _,r⟩
    · exact n ⟨j,mem_singleton_self _,u⟩

theorem four (s : Safe g) : (sys g).Bound 4 := fourLight g (safeLight g s)

theorem sixCritical (rank : Lower g 4 (fun _ => True))
    (crit : ∀ i : X, 2 ≤ i.val → i.val < 8 → Lower g 3 (fun x => x ≠ 8 ∧ x ≠ i)) :
    (sys g).Bound 4 := four g (bridge g rank crit)

theorem fourProduct (safe : Safe g)
    {V H : Type} [Fintype H] (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (label : V → X ⊕ Y)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim (sys g).f (sys g).g (label v) x) :
    4 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.productOfBound _ _ (four g safe) G J U R label onto hor

theorem safeIff : Safe g ↔ Lower g 4 (fun _ => True) ∧
    ∀ i : X, 2 ≤ i.val → i.val < 8 → Lower g 3 (fun x => x ≠ 8 ∧ x ≠ i) := by
  refine ⟨fun s => ⟨?_,?_⟩,fun h => bridge g h.1 h.2⟩
  · intro E l ok short
    obtain ⟨x,u,v⟩ := s E l (fun a m => List.mem_append_left _ (ok a m)) short
    exact ⟨x,trivial,u,v⟩
  · intro i lo hi E l ok short
    have aux : ∀ j : X, 2 ≤ j.val → j.val < 8 →
        ∃ a ∈ K, a.testBit 8 = true ∧ a.testBit j.val = true := by decide +kernel
    obtain ⟨a,m,e,f⟩ := aux i lo hi
    have inc : ∀ b ∈ a::l, b ∈ K := by
      intro b h
      rcases List.mem_cons.mp h with rfl|h
      · exact m
      · exact List.mem_append_left _ (ok b h)
    obtain ⟨x,u,v⟩ := s E _ inc (by rw [List.length_cons];omega)
    have miss : ¬ a.testBit x.val = true := fun p => v ⟨a,List.mem_cons_self,p⟩
    refine ⟨x,⟨?_,?_⟩,u,?_⟩
    · intro h;subst x;exact miss e
    · intro h;subst x;exact miss f
    · rintro ⟨b,t,w⟩
      exact v ⟨b,List.mem_cons_of_mem _ t,w⟩
def single (_ : Unit) (x : X) := (88 : ℕ).testBit x.val = true

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem rank88 : Rank single := by
  have test : ∀ a ∈ 88::real, ∀ b ∈ 88::real, ∀ c ∈ 88::real, ∃ x : X,
      ¬ a.testBit x.val = true ∧ ¬ b.testBit x.val = true ∧ ¬ c.testBit x.val = true :=
    by decide +kernel
  intro E l sub lt
  have u : (88 : ℕ) ∈ 88::real := List.mem_cons_self
  have p (a) (t : a ∈ l) : a ∈ 88::real := List.mem_cons_of_mem _ (sub a t)
  match l with
  | [] =>
    obtain ⟨x,n,_⟩ := test _ u _ u _ u
    exact ⟨x,fun ⟨_,_,f⟩ => n f,by simp⟩
  | [a] =>
    obtain ⟨x,n,r,_⟩ := test _ u _ (p a (by simp)) _ u
    exact ⟨x,fun ⟨_,_,f⟩ => n f,by simpa using r⟩
  | [a,b] =>
    obtain ⟨x,n,r,t⟩ := test _ u _ (p a (by simp)) _ (p b (by simp))
    refine ⟨x,fun ⟨_,_,f⟩ => n f,?_⟩
    simp [r,t]
  | a::b::c::l =>
    simp only [List.length_cons] at lt
    have z : E = ∅ := card_eq_zero.mp (by omega)
    have nil : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    obtain ⟨x,n,r,t⟩ := test _ (p a (by simp)) _ (p b (by simp)) _ (p c (by simp))
    exact ⟨x,by simp [z],by simp [n,r,t]⟩

theorem strict88 : Light single ∧ ¬ Safe single ∧ (sys single).Bound 4 := by
  have light : Light single := ⟨rank88,by unfold Avoid single; decide +kernel⟩
  refine ⟨light,?_,fourLight _ light⟩
  intro s
  have bad := s {()} [39,384] (by decide +kernel) (by simp)
  have no : ¬ ∃ x : X, ¬ (∃ j ∈ ({()} : Finset Unit), single j x) ∧
      ¬ (∃ a ∈ ([39,384] : List ℕ), a.testBit x.val = true) := by
    unfold single
    decide +kernel
  exact no bad

def Critical (i : X) := Lower g 3 (fun x => x ≠ 8 ∧ x ≠ i)

theorem twoTests (h : Critical g 7) (k : Critical g 5 ∨ Critical g 6) : Avoid g := by
  classical
  intro j
  constructor
  · intro t
    obtain ⟨x,⟨p,q⟩,n,v⟩ := h {j} [71] (by decide +kernel) (by simp)
    have loc : ∀ y : X, y ≠ 8 → y ≠ 7 →
        (¬ ∃ a ∈ ([71] : List ℕ), a.testBit y.val = true) →
        y = 3 ∨ y = 4 ∨ y = 5 := by decide +kernel
    apply n
    exact ⟨j,mem_singleton_self _,by rcases loc x p q v with rfl|rfl|rfl <;> tauto⟩
  · intro t
    have rule (x : X) (l : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 7) : g j x := by
      rcases l with rfl|rfl|rfl|rfl <;> tauto
    rcases k with s|s
    · obtain ⟨x,⟨p,q⟩,n,v⟩ := s {j} [71] (by decide +kernel) (by simp)
      have loc : ∀ y : X, y ≠ 8 → y ≠ 5 →
          (¬ ∃ a ∈ ([71] : List ℕ), a.testBit y.val = true) →
          y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 7 := by decide +kernel
      exact n ⟨j,mem_singleton_self _,rule x (loc x p q v)⟩
    · obtain ⟨x,⟨p,q⟩,n,v⟩ := s {j} [39] (by decide +kernel) (by simp)
      have loc : ∀ y : X, y ≠ 8 → y ≠ 6 →
          (¬ ∃ a ∈ ([39] : List ℕ), a.testBit y.val = true) →
          y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 7 := by decide +kernel
      exact n ⟨j,mem_singleton_self _,rule x (loc x p q v)⟩

theorem twoCritical (r : Rank g) (h : Critical g 7) (k : Critical g 5 ∨ Critical g 6) :
    (sys g).Bound 4 := fourLight g ⟨r,twoTests g h k⟩

theorem lightProduct (r : Rank g) (exclude : Avoid g)
    {V H : Type} [Fintype H] (G : SimpleGraph V) (J : SimpleGraph H)
    (U : Finset V) (R : Finset H) (label : V → X ⊕ Y)
    (onto : ∀ x, ∃ v ∈ U, label v = .inl x)
    (hor : ∀ v u x, label u = .inl x → closed G v u →
      Sum.elim (sys g).f (sys g).g (label v) x) :
    4 * gamma (closed J) R ≤ gamma (closed (G □ J)) (U ×ˢ R) :=
  System.productOfBound _ _ (fourLight g ⟨r,exclude⟩) G J U R label onto hor

theorem fourUpper : ∃ l : List ℕ, l.length = 4 ∧ (∀ a ∈ l, a ∈ real) ∧
    ∀ x : X, ∃ a ∈ l, a.testBit x.val = true := by
  exact ⟨[228,39,24,256],by decide +kernel⟩

theorem sevenFails : ¬ Critical single 7 := by
  intro h
  have bad := h {()} [39] (by decide +kernel) (by simp)
  have no : ¬ ∃ x : X, (x ≠ 8 ∧ x ≠ 7) ∧ ¬ (∃ j ∈ ({()} : Finset Unit), single j x) ∧
      ¬ (∃ a ∈ ([39] : List ℕ), a.testBit x.val = true) := by
    unfold single
    decide +kernel
  exact no bad
end Relative.Four
