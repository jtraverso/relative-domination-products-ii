import Relative.AnchorTree
namespace Relative.AnchorTree
open Tree Static Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000

/-- Each leaf lists selected profiles and representatives for every
color that could still escape being forced at this selection. -/
def node1 : Tree := split 4 (leaf [0, 7, 14] [10]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 7, 14] [10]) else
    if y = 9 then (leaf [0, 12, 15] [9]) else
    if y = 10 then (leaf [0, 7, 14] [10]) else
    if y = 7 then (leaf [0, 7, 14] [10]) else
    if y = 6 then (leaf [0, 11, 12] [6]) else
    (leaf [] []))
def node2 : Tree := split 8 (leaf [0, 5, 13] [9]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 5, 13] [9]) else
    if y = 9 then (leaf [0, 5, 13] [9]) else
    if y = 10 then (leaf [0, 6, 8] [9]) else
    if y = 7 then (leaf [0, 5, 13] [9]) else
    if y = 6 then (leaf [0, 6, 11] [10]) else
    (leaf [] []))
def node3 : Tree := split 4 (leaf [0, 5, 12] [9]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 5, 12] [9]) else
    if y = 9 then (leaf [0, 5, 12] [9]) else
    if y = 10 then (leaf [0, 7, 14] [10]) else
    if y = 7 then (leaf [0, 5, 12] [9]) else
    if y = 6 then node2 else
    (leaf [] []))
def node4 : Tree := split 2 (leaf [3, 11, 12] [0]) (leaf [] [])
  (fun y => if y = 0 then (leaf [3, 11, 12] [0]) else
    if y = 9 then (leaf [2, 15, 16] [10]) else
    if y = 10 then (leaf [2, 11, 16] [6]) else
    if y = 7 then (leaf [2, 14, 16] [10]) else
    if y = 6 then (leaf [2, 11, 16] [10]) else
    (leaf [] []))
def node5 : Tree := split 3 (leaf [1, 12, 15] [9]) (leaf [] [])
  (fun y => if y = 0 then (leaf [1, 12, 15] [9]) else
    if y = 9 then (leaf [1, 12, 15] [9]) else
    if y = 10 then (leaf [1, 3, 14] [7]) else
    if y = 7 then (leaf [1, 3, 14] [10]) else
    if y = 6 then node4 else
    (leaf [] []))
def node6 : Tree := split 1 (leaf [15, 16] [9, 10]) (leaf [] [])
  (fun y => if y = 0 then node5 else
    if y = 9 then (leaf [15, 16] [9, 10]) else
    if y = 10 then (leaf [15, 16] [9, 10]) else
    if y = 7 then (leaf [1, 14, 16] [10]) else
    if y = 6 then (leaf [1, 11, 16] [10]) else
    (leaf [] []))
def node7 : Tree := split 8 (leaf [0, 11, 13] [6]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 11, 13] [6]) else
    if y = 9 then (leaf [0, 5, 8] [10]) else
    if y = 10 then (leaf [0, 5, 8] [9]) else
    if y = 7 then node6 else
    if y = 6 then (leaf [0, 8, 13] [9]) else
    (leaf [] []))
def node8 : Tree := split 8 (leaf [0, 5, 11] [10]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 5, 11] [10]) else
    if y = 9 then (leaf [0, 5, 8] [10]) else
    if y = 10 then (leaf [0, 5, 8] [9]) else
    if y = 7 then (leaf [1, 4, 14] [7]) else
    if y = 6 then (leaf [0, 5, 11] [10]) else
    (leaf [] []))
def node9 : Tree := split 8 (leaf [0, 11, 13] [6]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 11, 13] [6]) else
    if y = 9 then (leaf [0, 8, 13] [6]) else
    if y = 10 then (leaf [1, 4, 14] [10]) else
    if y = 7 then (leaf [1, 4, 14] [10]) else
    if y = 6 then (leaf [0, 8, 13] [9]) else
    (leaf [] []))
def node10 : Tree := split 4 (leaf [0, 11, 12] [6]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 11, 12] [6]) else
    if y = 9 then node7 else
    if y = 10 then node8 else
    if y = 7 then node9 else
    if y = 6 then (leaf [0, 11, 12] [6]) else
    (leaf [] []))
def node11 : Tree := split 5 node1 (leaf [] [])
  (fun y => if y = 0 then (leaf [5, 11, 16] [10]) else
    if y = 9 then (leaf [5, 15, 16] [10]) else
    if y = 10 then (leaf [5, 11, 16] [0]) else
    if y = 7 then node3 else
    if y = 6 then node10 else
    (leaf [] []))
def node12 : Tree := split 8 (leaf [0, 5, 11] [10]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 5, 11] [10]) else
    if y = 9 then (leaf [0, 5, 8] [10]) else
    if y = 10 then (leaf [0, 5, 8] [9]) else
    if y = 7 then (leaf [0, 6, 13] [7]) else
    if y = 5 then (leaf [0, 5, 11] [10]) else
    (leaf [] []))
def node13 : Tree := split 4 (leaf [0, 6, 7] [10]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 6, 7] [10]) else
    if y = 9 then (leaf [0, 6, 7] [10]) else
    if y = 10 then (leaf [0, 6, 7] [10]) else
    if y = 7 then (leaf [0, 6, 7] [10]) else
    if y = 5 then node12 else
    (leaf [] []))
def node14 : Tree := split 5 (leaf [0, 7, 13] [9]) node13
  (fun y => if y = 0 then (leaf [5, 11, 16] [10]) else
    if y = 9 then (leaf [5, 15, 16] [10]) else
    if y = 10 then (leaf [5, 11, 16] [0]) else
    if y = 7 then (leaf [0, 7, 13] [9]) else
    (leaf [] []))
def node15 : Tree := split 8 (leaf [0, 5, 11] [10]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 5, 11] [10]) else
    if y = 9 then (leaf [0, 5, 8] [10]) else
    if y = 10 then (leaf [0, 5, 8] [9]) else
    if y = 7 then (leaf [0, 6, 13] [9]) else
    if y = 5 then (leaf [0, 5, 11] [10]) else
    (leaf [] []))
def node16 : Tree := split 4 (leaf [0, 6, 12] [9]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 6, 12] [9]) else
    if y = 9 then (leaf [0, 6, 12] [9]) else
    if y = 10 then (leaf [1, 4, 7] [9]) else
    if y = 7 then (leaf [0, 6, 12] [9]) else
    if y = 5 then node15 else
    (leaf [] []))
def node17 : Tree := split 5 (leaf [0, 7, 13] [9]) node16
  (fun y => if y = 0 then (leaf [5, 11, 16] [10]) else
    if y = 9 then (leaf [5, 15, 16] [10]) else
    if y = 10 then (leaf [5, 11, 16] [0]) else
    if y = 7 then (leaf [0, 7, 13] [9]) else
    (leaf [] []))
def node18 : Tree := split 6 (leaf [0, 11, 16] [10]) node11
  (fun y => if y = 0 then (leaf [0, 11, 16] [10]) else
    if y = 9 then node14 else
    if y = 10 then (leaf [0, 11, 16] [10]) else
    if y = 7 then node17 else
    (leaf [] []))
def node19 : Tree := split 4 (leaf [0, 5, 7] [10]) (leaf [] [])
  (fun y => if y = 0 then (leaf [0, 5, 7] [10]) else
    if y = 9 then (leaf [0, 5, 7] [10]) else
    if y = 10 then (leaf [0, 5, 7] [10]) else
    if y = 6 then (leaf [0, 6, 7] [10]) else
    if y = 5 then (leaf [0, 5, 7] [10]) else
    (leaf [] []))
def node20 : Tree := split 5 (leaf [0, 7, 13] [6]) node19
  (fun y => if y = 0 then (leaf [5, 11, 16] [10]) else
    if y = 9 then (leaf [5, 15, 16] [10]) else
    if y = 10 then (leaf [5, 11, 16] [0]) else
    if y = 6 then (leaf [0, 7, 13] [6]) else
    (leaf [] []))
def node21 : Tree := split 6 (leaf [0, 11, 16] [10]) node20
  (fun y => if y = 0 then (leaf [0, 11, 16] [10]) else
    if y = 9 then (leaf [0, 16] [9, 10]) else
    if y = 10 then (leaf [0, 11, 16] [10]) else
    (leaf [] []))
def node22 : Tree := split 7 (leaf [0, 14, 16] [10]) node18
  (fun y => if y = 0 then (leaf [0, 14, 16] [10]) else
    if y = 9 then node21 else
    if y = 10 then (leaf [0, 14, 16] [10]) else
    (leaf [] []))
def node23 : Tree := split 10 (leaf [15, 16] [1, 9]) node22
  (fun y => if y = 0 then (leaf [0, 11, 16] [6]) else
    if y = 9 then (leaf [15, 16] [1, 9]) else
    (leaf [] []))
def node24 : Tree := split 9 (leaf [15, 16] [1, 10]) node23
  (fun y => if y = 0 then (leaf [0, 15, 16] [10]) else
    (leaf [] []))
def node25 : Tree := split 0 (leaf [5, 11, 16] [10]) node24
  (fun _ => (leaf [] []))

theorem verified : check 12 node25 ∅ some = true := by decide +kernel

theorem noFive (K : C → X → Prop) : ¬ Anchors real hit (fun a => a.card ≤ 3) K := by
  intro h
  obtain ⟨f,b⟩ := assign K h
  exact sound h b _ _ (by simp [Distinct]) (fun _ => rfl) verified
end Relative.AnchorTree
