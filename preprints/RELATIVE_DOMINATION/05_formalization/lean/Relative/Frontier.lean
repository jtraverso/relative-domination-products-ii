import Relative.Input
namespace Relative.Input
open Finset
def baseList : List ℕ := [15,39,7,25,24,98,96,384,384,512,1024,640,1280,1040,576,193,316]
def order : List ℕ := [4,9,10,7,8,2,6,5,1,0,3]
def many (L : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | 1, m => order.any fun x => !(m.testBit x)
  | k+2, m => order.any fun x => !(m.testBit x) &&
    L.all (fun i => !(i.testBit x) || many L (k+1) (m ||| i))
def valid (xs : List ℕ) := many (baseList ++ xs) 5 0
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

theorem step (i k : ℕ) (a : ((entries.drop i).take k).all valid = true)
    (b : (entries.drop (i+k)).all valid = true) : (entries.drop i).all valid = true := by
  conv => lhs; arg 1; rw [← List.take_append_drop k (entries.drop i)]
  rw [List.all_append,List.drop_drop,a,b];rfl
theorem part0 : ((entries.drop 0).take 4).all valid = true := by decide +kernel
theorem part4 : ((entries.drop 4).take 4).all valid = true := by decide +kernel
theorem part8 : ((entries.drop 8).take 4).all valid = true := by decide +kernel
theorem part12 : ((entries.drop 12).take 4).all valid = true := by decide +kernel
theorem part16 : ((entries.drop 16).take 4).all valid = true := by decide +kernel
theorem part20 : ((entries.drop 20).take 14).all valid = true := by decide +kernel
theorem part34 : ((entries.drop 34).take 14).all valid = true := by decide +kernel
theorem part48 : ((entries.drop 48).take 14).all valid = true := by decide +kernel
theorem part62 : ((entries.drop 62).take 14).all valid = true := by decide +kernel
theorem part76 : ((entries.drop 76).take 14).all valid = true := by decide +kernel
theorem part90 : ((entries.drop 90).take 14).all valid = true := by decide +kernel
theorem part104 : ((entries.drop 104).take 14).all valid = true := by decide +kernel
theorem part118 : ((entries.drop 118).take 14).all valid = true := by decide +kernel
theorem part132 : ((entries.drop 132).take 14).all valid = true := by decide +kernel
theorem part146 : ((entries.drop 146).take 14).all valid = true := by decide +kernel
theorem part160 : ((entries.drop 160).take 14).all valid = true := by decide +kernel
theorem part174 : ((entries.drop 174).take 14).all valid = true := by decide +kernel
theorem part188 : ((entries.drop 188).take 14).all valid = true := by decide +kernel
theorem part202 : ((entries.drop 202).take 14).all valid = true := by decide +kernel
theorem part216 : ((entries.drop 216).take 14).all valid = true := by decide +kernel
theorem part230 : ((entries.drop 230).take 14).all valid = true := by decide +kernel
theorem tested : entries.all valid = true := by
  change (entries.drop 0).all valid = true
  apply step 0 4 part0
  apply step 4 4 part4
  apply step 8 4 part8
  apply step 12 4 part12
  apply step 16 4 part16
  apply step 20 14 part20
  apply step 34 14 part34
  apply step 48 14 part48
  apply step 62 14 part62
  apply step 76 14 part76
  apply step 90 14 part90
  apply step 104 14 part104
  apply step 118 14 part118
  apply step 132 14 part132
  apply step 146 14 part146
  apply step 160 14 part160
  apply step 174 14 part174
  apply step 188 14 part188
  apply step 202 14 part202
  apply step 216 14 part216
  apply step 230 14 part230
  decide +kernel

theorem length : entries.length = 244 := by decide +kernel

theorem sound (L : List ℕ) (k mask : ℕ) (s : Finset ℕ) (ok : many L k mask = true)
    (inL : ∀ i ∈ s, i ∈ L)
    (cover : ∀ x ∈ order, mask.testBit x = true ∨ ∃ i ∈ s, i.testBit x = true) :
    k ≤ s.card := by
  induction k generalizing mask s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [many,List.any_eq_true] at ok
      obtain ⟨x,hx,e⟩ := ok
      obtain ⟨i,hi,_⟩ := (cover x hx).resolve_left (by simpa using e)
      exact card_pos.mpr ⟨i,hi⟩
    | succ k =>
      rw [many,List.any_eq_true] at ok
      obtain ⟨x,hx,e⟩ := ok
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at e
      obtain ⟨i,hi,hit⟩ := (cover x hx).resolve_left (by simp [e.1])
      have b := e.2 i (inL _ hi)
      simp only [hit,Bool.not_true,Bool.false_or] at b
      have rest : ∀ y ∈ order, (mask ||| i).testBit y = true ∨
          ∃ j ∈ s.erase i, j.testBit y = true := by
        intro y hy
        rw [Nat.testBit_or,Bool.or_eq_true]
        rcases cover y hy with g|⟨j,hj,jy⟩
        · exact .inl (.inl g)
        · by_cases eq : j = i
          · exact .inl (.inr (eq ▸ jy))
          · exact .inr ⟨j,mem_erase.mpr ⟨eq,hj⟩,jy⟩
      have step := ih _ _ b (fun _ g => inL _ (mem_erase.mp g).2) rest
      have eq := card_erase_add_one hi
      omega

def Covers (xs : List ℕ) (s : Finset ℕ) :=
  (∀ i ∈ s, i ∈ baseList ++ xs) ∧ (∀ x : Fin 11, ∃ i ∈ s, i.testBit x.val = true)

theorem five (xs : List ℕ) (hx : xs ∈ entries) :
    (∃ s, Covers xs s ∧ s.card = 5) ∧ (∀ s, Covers xs s → 5 ≤ s.card) := by
  constructor
  · let s : Finset ℕ := {15,39,384,1040,576}
    have ok : Covers [] s := by unfold Covers;decide +kernel
    refine ⟨s,⟨?_,ok.2⟩,by decide +kernel⟩
    intro i hi
    exact List.mem_append_left _ (by simpa using ok.1 _ hi)
  · intro s h
    have t := List.all_eq_true.mp tested xs hx
    refine sound _ _ _ _ t h.1 ?_
    intro i hi
    have n : i < 11 := by simp [order] at hi;omega
    exact Or.inr (h.2 ⟨i,n⟩)
end Relative.Input
