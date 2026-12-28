import Relative.AnchorBounds
namespace Relative.Reception
open Bits AnchorTree Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

def step (x p : ℕ) : List ℕ → List ℕ
  | [] => [x &&& p]
  | y :: ys => (y ||| (x &&& p)) :: step x y ys

def layers (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => step x (full n) (layers n xs)

theorem stepSpec (i x p : ℕ) (ys : List ℕ) (k : ℕ) :
    sat i ((step x p ys)[k]?.getD 0) ↔ sat i (ys[k]?.getD 0) ∨
      (sat i x ∧ sat i ((p::ys)[k]?.getD 0)) := by
  induction ys generalizing p k with
  | nil => cases k <;> simp [step]
  | cons y ys ih =>
    cases k with
    | zero => simp [step]
    | succ k => simp only [step,List.getElem?_cons_succ,ih]

theorem layersSpec {n i : ℕ} (lt : i < 2^n) (l : List ℕ) (k : ℕ) :
    sat i ((layers n l)[k]?.getD 0) ↔ k < wt i l := by
  induction l generalizing k with
  | nil => simp [layers,wt]
  | cons x xs ih =>
    rw [layers,stepSpec,ih]
    have h : sat i (((full n)::layers n xs)[k]?.getD 0) ↔ k ≤ wt i xs := by
      cases k <;> simp [fullSpec,lt,ih]; omega
    rw [h]
    simp only [wt,List.countP_cons,sat]
    cases x.testBit i <;> simp; omega

def tests (j : Fin 39) : ℕ := [7,7,7,9,9,24,34,44,50,69,80,96,96,104,129,136,192,224,
  278,278,290,388,400,448,512,512,512,512,536,640,768,1024,1024,1024,1024,1024,1024,1304,1536][j.val]!
def dual (j : Fin 13) : Finset P := [
  {7},{10},{10},{1,9},{5,11,16},{9,15,16},{0,5,7,13},{0,5,11,12},{0,7,13,14},
  {0,12,14,16},{1,4,7,14},{1,4,12,14},{1,4,12,15}][j.val]!

def left := (List.finRange 39).map (fun j => forceW (tests j))
def failure := anyW [0,1,2,3,4] fun k =>
  (layers 17 left)[8*k]?.getD 0 &&& neg 17 (ge 17 cost (k+1))

theorem feasible : failure = 0 := by decide +kernel

def receives (a : Finset P) :=
  anyW rows (fun x => if real x ∈ a then input 11 x.val else 0) |||
  neg 11 (anyW rows (fun x => if ∃ p ∈ a, hit p x then 0 else input 11 x.val))
def right := (List.finRange 13).map fun j => receives (dual j)
theorem enough : (layers 11 right)[7]?.getD 0 = full 11 := by decide +kernel
theorem costSum : ((List.finRange 13).map fun j => (dual j).card).sum = 39 := by decide +kernel
theorem positive : ∀ j, ∃ x, member tests j x := by unfold member;decide +kernel

end Relative.Reception
