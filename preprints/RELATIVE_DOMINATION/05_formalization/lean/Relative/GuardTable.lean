import Relative.GuardTest
namespace Relative.Packets
open ShapeTree
abbrev Index := Fin 19
def row : ℕ → I → ℕ
  | 0 => (Eight.v 7 11 5 10 112 176 80 160)
  | 1 => (Eight.v 7 11 21 42 84 168 80 160)
  | 2 => (Eight.v 7 11 13 14 112 176 80 160)
  | 3 => (Eight.v 7 11 13 14 112 176 208 224)
  | 4 => (Eight.v 15 19 37 9 82 164 80 160)
  | 5 => (Eight.v 15 19 37 73 146 36 72 144)
  | 6 => (Eight.v 15 19 37 73 50 52 200 192)
  | 7 => (Eight.v 15 51 69 9 146 34 68 144)
  | 8 => (Eight.v 15 51 69 137 82 34 84 136)
  | 9 => (Eight.v 15 51 69 137 82 162 84 168)
  | 10 => (Eight.v 15 51 21 73 22 162 72 160)
  | 11 => (Eight.v 15 51 85 9 150 34 68 144)
  | 12 => (Eight.v 15 51 85 137 22 34 68 136)
  | 13 => (Eight.v 15 51 85 137 22 98 100 136)
  | 14 => (Eight.v 15 51 85 137 150 34 68 152)
  | 15 => (Eight.v 15 51 85 137 150 98 100 152)
  | 16 => (Eight.v 15 51 53 9 86 166 80 160)
  | 17 => (Eight.v 15 7 7 57 88 168 80 160)
  | 18 => (Eight.v 15 23 39 73 146 36 72 144)
  | _ => fun _ => 0

def labels : ℕ → Label
  | 0 => (Eight.v 0 0 3 0 1 2 1 2)
  | 1 => (Eight.v 0 0 0 2 1 2 1 2)
  | 2 => (Eight.v 3 0 0 0 1 2 1 2)
  | 3 => (Eight.v 3 0 0 0 1 1 2 2)
  | 4 => (Eight.v 0 1 2 0 1 2 1 2)
  | 5 => (Eight.v 1 2 0 1 2 0 1 2)
  | 6 => (Eight.v 0 0 0 0 1 1 2 2)
  | 7 => (Eight.v 1 0 1 3 2 0 1 2)
  | 8 => (Eight.v 2 0 1 2 1 0 1 2)
  | 9 => (Eight.v 0 0 0 0 1 2 1 2)
  | 10 => (Eight.v 0 2 0 1 0 2 1 2)
  | 11 => (Eight.v 1 0 1 3 2 0 1 2)
  | 12 => (Eight.v 2 0 1 2 1 0 1 2)
  | 13 => (Eight.v 2 0 0 2 0 1 1 2)
  | 14 => (Eight.v 1 0 1 2 2 0 1 2)
  | 15 => (Eight.v 0 2 2 0 2 1 1 2)
  | 16 => (Eight.v 0 2 2 0 1 2 1 2)
  | 17 => (Eight.v 0 0 0 2 1 2 1 2)
  | 18 => (Eight.v 1 2 0 1 2 0 1 2)
  | _ => fun _ => 0
def graph (k : Index) : M 8 := fun i j => (row k.val i).testBit j.val
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
theorem nineteen : ∀ k : Index, Test (graph k) (labels k.val) := by
  decide +kernel
end Relative.Packets
