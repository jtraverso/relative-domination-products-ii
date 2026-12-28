import Relative.DuoBranch
namespace Relative.Packets.Duo
inductive Cert (k : Idx) : Prop where
  | plain (a : Label) (test : Test (matrix k) a) (avoid : ∀ i, a i ≠ 3)
  | triple (a b c : Label) (ta : Test (matrix k) a) (tb : Test (matrix k) b)
      (tc : Test (matrix k) c) (d : ∀ i, (a i = 3 → b i ≠ 3 ∧ c i ≠ 3) ∧ (b i = 3 → c i ≠ 3))
  | forced (a b : Label) (i j w : I) (ta : Test (matrix k) a) (tb : Test (matrix k) b)
      (d : ∀ z, a z = 3 → b z ≠ 3) (e : a w ≠ 3 ∧ b w ≠ 3) (f : cover (matrix k) i j w = true)
  | last (d : k = 20 ∨ k = 27 ∨ k = 41)
end Relative.Packets.Duo
