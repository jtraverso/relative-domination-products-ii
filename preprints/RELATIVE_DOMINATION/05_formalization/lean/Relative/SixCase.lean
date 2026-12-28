import Relative.ThreeColors
namespace Relative.SixCase
open Three
abbrev V := Fin 6
def vec {α : Type} (a b c d e f : α) (x : V) := match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f
abbrev Matrix := V → V → Bool

def Shape (P : Matrix) (c : V → C) : Prop :=
  (∀ k, (∃ i, ∀ y, c y = k → P i y = true) ∨
      (∃ i j, ∀ y, c y = k → y = i ∨ y = j)) ∧
  (∀ i k, c i ≠ k → ∃ y, c y = k ∧ P i y = false) ∧
  (∀ i j, c i ≠ c j → ∃ y, c y ≠ c i ∧ c y ≠ c j ∧ P i y = false ∧ P j y = false) ∧
  (∀ k, ∃ i, c i = k ∧ ((∀ y, c y = k → P i y = true) ∨ (∀ y, P i y = true → c y = k)))

instance (P : Matrix) (c : V → C) : Decidable (Shape P c) := by unfold Shape;infer_instance

inductive Cert where
  | join (i j : V)
  | big (i j k : V)
  | colors (c : V → C)

def check (P : Matrix) (b : Cert) : Bool :=
  match b with
  | .join i j => decide (∀ z, P i z = true ∨ P j z = true)
  | .big i j k => decide (∀ z, P i z = true ∨ z = j ∨ z = k)
  | .colors c => decide (Shape P c)

def mat (a b c d e f g h i j : Bool) : Matrix :=
  vec (vec true true true false false false)
    (vec true true a b c d)
    (vec true a true e f g)
    (vec false b e true h i)
    (vec false c f h true j)
    (vec false d g i j true)

def proofFor (a b c d e f g h i j : Bool) : Cert :=
  if a then
    if b then
      if j then
        if h then
          if i then
            if c then
              if d then
                .join 0 1
              else
                if e then
                  if f then
                    if g then
                      .join 0 2
                    else
                      .join 0 3
                  else
                    .join 0 3
                else
                  .join 0 3
            else
              if e then
                if f then
                  if g then
                    .join 0 2
                  else
                    .join 0 3
                else
                  .join 0 3
              else
                .join 0 3
          else
            if c then
              if d then
                .join 0 1
              else
                if e then
                  if f then
                    if g then
                      .join 0 2
                    else
                      .join 0 4
                  else
                    .join 0 4
                else
                  .join 0 4
            else
              if e then
                if f then
                  if g then
                    .join 0 2
                  else
                    .join 0 4
                else
                  .join 0 4
              else
                .join 0 4
        else
          if i then
            if c then
              if d then
                .join 0 1
              else
                if e then
                  if f then
                    if g then
                      .join 0 2
                    else
                      .join 0 5
                  else
                    .join 0 5
                else
                  .join 0 5
            else
              if e then
                if f then
                  if g then
                    .join 0 2
                  else
                    .join 0 5
                else
                  .join 0 5
              else
                .join 0 5
          else
            if c then
              if d then
                .join 0 1
              else
                if g then
                  if e then
                    if f then
                      .join 0 2
                    else
                      .join 1 2
                  else
                    .join 1 2
                else
                  .join 1 4
            else
              if f then
                if g then
                  if e then
                    .join 0 2
                  else
                    .join 1 2
                else
                  if d then
                    .join 1 2
                  else
                    .join 1 4
              else
                .join 1 4
      else
        if c then
          if d then
            .join 0 1
          else
            if g then
              if i then
                if h then
                  if e then
                    if f then
                      .join 0 2
                    else
                      .join 0 3
                  else
                    .join 0 3
                else
                  if e then
                    if f then
                      .join 0 2
                    else
                      .join 1 2
                  else
                    .join 1 2
              else
                if e then
                  if f then
                    .join 0 2
                  else
                    .join 1 2
                else
                  .join 1 2
            else
              if i then
                if h then
                  .join 0 3
                else
                  .join 1 3
              else
                .join 1 5
        else
          if d then
            if f then
              if i then
                if h then
                  if e then
                    if g then
                      .join 0 2
                    else
                      .join 0 3
                  else
                    .join 0 3
                else
                  if e then
                    if g then
                      .join 0 2
                    else
                      .join 1 2
                  else
                    .join 1 2
              else
                if e then
                  if g then
                    .join 0 2
                  else
                    .join 1 2
                else
                  .join 1 2
            else
              if h then
                if i then
                  .join 0 3
                else
                  .join 1 3
              else
                .join 1 4
          else
            if e then
              if f then
                if g then
                  .join 0 2
                else
                  if i then
                    if h then
                      .join 0 3
                    else
                      .join 2 3
                  else
                    .join 2 5
              else
                if g then
                  if h then
                    if i then
                      .join 0 3
                    else
                      .join 2 3
                  else
                    .join 2 4
                else
                  if i then
                    if h then
                      .join 0 3
                    else
                      .big 1 4 5
                  else
                    .big 1 4 5
            else
              if i then
                if h then
                  .join 0 3
                else
                  if f then
                    if g then
                      .join 1 2
                    else
                      .join 2 3
                  else
                    .big 1 4 5
              else
                if f then
                  if g then
                    .join 1 2
                  else
                    .big 1 4 5
                else
                  if g then
                    if h then
                      .join 2 3
                    else
                      .big 1 4 5
                  else
                    .big 1 4 5
    else
      if e then
        if j then
          if h then
            if i then
              if f then
                if g then
                  .join 0 2
                else
                  .join 0 3
              else
                .join 0 3
            else
              if f then
                if g then
                  .join 0 2
                else
                  .join 0 4
              else
                .join 0 4
          else
            if i then
              if f then
                if g then
                  .join 0 2
                else
                  .join 0 5
              else
                .join 0 5
            else
              if f then
                if g then
                  .join 0 2
                else
                  if d then
                    .join 1 2
                  else
                    .join 2 4
              else
                if c then
                  if d then
                    .join 1 2
                  else
                    if g then
                      .join 1 2
                    else
                      .join 2 4
                else
                  .join 2 4
        else
          if f then
            if g then
              .join 0 2
            else
              if i then
                if h then
                  .join 0 3
                else
                  if d then
                    .join 1 2
                  else
                    if c then
                      .join 1 3
                    else
                      .join 2 3
              else
                if d then
                  .join 1 2
                else
                  .join 2 5
          else
            if c then
              if i then
                if h then
                  .join 0 3
                else
                  if d then
                    .join 1 2
                  else
                    if g then
                      .join 1 2
                    else
                      .join 1 3
              else
                if d then
                  .join 1 2
                else
                  if g then
                    .join 1 2
                  else
                    .big 1 3 5
            else
              if h then
                if i then
                  .join 0 3
                else
                  if d then
                    .join 1 3
                  else
                    if g then
                      .join 2 3
                    else
                      .big 2 4 5
              else
                if g then
                  .join 2 4
                else
                  if d then
                    .big 1 3 4
                  else
                    .big 2 4 5
      else
        if h then
          if i then
            .join 0 3
          else
            if j then
              .join 0 4
            else
              if d then
                .join 1 3
              else
                if g then
                  .join 2 3
                else
                  if c then
                    .big 1 3 5
                  else
                    if f then
                      .big 2 3 5
                    else
                      .colors (fun u => (vec 0 0 0 1 1 2) u)
        else
          if c then
            if i then
              if j then
                .join 0 5
              else
                .join 1 3
            else
              if d then
                .join 1 3
              else
                if f then
                  if g then
                    .join 2 3
                  else
                    .big 1 3 5
                else
                  .big 1 3 5
          else
            if d then
              if i then
                if j then
                  .join 0 5
                else
                  if f then
                    .join 2 3
                  else
                    .big 1 3 4
              else
                if f then
                  if g then
                    .join 2 3
                  else
                    .big 1 3 4
                else
                  .big 1 3 4
            else
              if f then
                if i then
                  if j then
                    .join 0 5
                  else
                    .join 2 3
                else
                  if g then
                    .join 2 3
                  else
                    .big 2 3 5
              else
                if i then
                  if j then
                    .join 0 5
                  else
                    if g then
                      .big 2 3 4
                    else
                      .colors (fun u => (vec 0 0 0 1 2 1) u)
                else
                  if g then
                    .big 2 3 4
                  else
                    .colors (fun u => (vec 0 0 0 1 2 2) u)
  else
    if h then
      if i then
        if b then
          if c then
            if d then
              .join 0 1
            else
              if e then
                if f then
                  if g then
                    .join 0 2
                  else
                    .join 0 3
                else
                  .join 0 3
              else
                .join 0 3
          else
            if e then
              if f then
                if g then
                  .join 0 2
                else
                  .join 0 3
              else
                .join 0 3
            else
              .join 0 3
        else
          if e then
            if f then
              if g then
                .join 0 2
              else
                .join 0 3
            else
              .join 0 3
          else
            .join 0 3
      else
        if j then
          if b then
            if c then
              if d then
                .join 0 1
              else
                if e then
                  if f then
                    if g then
                      .join 0 2
                    else
                      .join 0 4
                  else
                    .join 0 4
                else
                  .join 0 4
            else
              if e then
                if f then
                  if g then
                    .join 0 2
                  else
                    .join 0 4
                else
                  .join 0 4
              else
                .join 0 4
          else
            if e then
              if f then
                if g then
                  .join 0 2
                else
                  .join 0 4
              else
                .join 0 4
            else
              .join 0 4
        else
          if d then
            if e then
              if c then
                if b then
                  .join 0 1
                else
                  if f then
                    if g then
                      .join 0 2
                    else
                      .join 1 2
                  else
                    .join 1 2
              else
                if f then
                  if g then
                    .join 0 2
                  else
                    .join 1 2
                else
                  .join 1 3
            else
              if b then
                if c then
                  .join 0 1
                else
                  if f then
                    .join 1 2
                  else
                    if g then
                      .join 2 3
                    else
                      .big 1 2 4
              else
                if f then
                  .join 1 4
                else
                  if c then
                    if g then
                      .join 2 4
                    else
                      .big 1 2 3
                  else
                    if g then
                      .colors (fun u => (vec 0 0 1 2 2 1) u)
                    else
                      .colors (fun u => (vec 0 1 0 2 2 1) u)
          else
            if g then
              if b then
                if f then
                  if e then
                    .join 0 2
                  else
                    .join 1 2
                else
                  if c then
                    .join 1 2
                  else
                    .join 2 3
              else
                if e then
                  if f then
                    .join 0 2
                  else
                    if c then
                      .join 1 2
                    else
                      .big 2 1 4
                else
                  if c then
                    .join 2 4
                  else
                    if f then
                      .big 2 1 3
                    else
                      .colors (fun u => (vec 0 0 1 2 2 1) u)
            else
              if e then
                if b then
                  if c then
                    .big 1 2 5
                  else
                    if f then
                      .big 2 1 5
                    else
                      .big 3 0 5
                else
                  if f then
                    .big 2 1 5
                  else
                    .colors (fun u => (vec 0 0 1 1 1 2) u)
              else
                if c then
                  if b then
                    .big 1 2 5
                  else
                    if f then
                      .big 4 0 5
                    else
                      .colors (fun u => (vec 0 1 0 1 1 2) u)
                else
                  if f then
                    .colors (fun u => (vec 0 0 1 1 1 2) u)
                  else
                    if b then
                      .colors (fun u => (vec 0 1 0 1 1 2) u)
                    else
                      .colors (fun u => (vec 0 0 1 2 2 1) u)
    else
      if d then
        if b then
          if c then
            .join 0 1
          else
            if f then
              if i then
                if j then
                  if e then
                    if g then
                      .join 0 2
                    else
                      .join 0 5
                  else
                    .join 0 5
                else
                  if e then
                    if g then
                      .join 0 2
                    else
                      .join 1 2
                  else
                    .join 1 2
              else
                if e then
                  if g then
                    .join 0 2
                  else
                    .join 1 2
                else
                  .join 1 2
            else
              if i then
                if j then
                  .join 0 5
                else
                  .big 1 2 4
              else
                if j then
                  if g then
                    .join 1 5
                  else
                    if e then
                      .join 2 5
                    else
                      .big 1 2 4
                else
                  .big 1 2 4
        else
          if e then
            if f then
              if g then
                .join 0 2
              else
                if i then
                  if j then
                    .join 0 5
                  else
                    .join 1 2
                else
                  .join 1 2
            else
              if j then
                if i then
                  .join 0 5
                else
                  if c then
                    .join 1 2
                  else
                    .join 2 5
              else
                if c then
                  .join 1 2
                else
                  if g then
                    .big 2 1 4
                  else
                    if i then
                      .colors (fun u => (vec 0 0 1 1 2 1) u)
                    else
                      .colors (fun u => (vec 0 1 0 0 2 1) u)
          else
            if i then
              if j then
                .join 0 5
              else
                if c then
                  if g then
                    .join 1 5
                  else
                    if f then
                      .join 2 5
                    else
                      .big 1 2 3
                else
                  if f then
                    .join 2 5
                  else
                    if g then
                      .big 5 0 4
                    else
                      .colors (fun u => (vec 0 1 0 2 1 2) u)
            else
              if c then
                .big 1 2 3
              else
                if f then
                  if g then
                    .big 2 1 3
                  else
                    if j then
                      .colors (fun u => (vec 0 0 1 2 1 1) u)
                    else
                      .colors (fun u => (vec 0 1 2 0 2 1) u)
                else
                  if g then
                    if j then
                      .big 5 0 3
                    else
                      .colors (fun u => (vec 0 0 1 2 2 1) u)
                  else
                    .colors (fun u => (vec 0 1 0 1 2 2) u)
      else
        if g then
          if e then
            if f then
              .join 0 2
            else
              if c then
                if i then
                  if j then
                    .join 0 5
                  else
                    .join 1 2
                else
                  .join 1 2
              else
                if i then
                  if j then
                    .join 0 5
                  else
                    .big 2 1 4
                else
                  if b then
                    if j then
                      .join 1 5
                    else
                      .big 2 1 4
                  else
                    .big 2 1 4
          else
            if b then
              if i then
                if j then
                  .join 0 5
                else
                  if c then
                    .join 1 2
                  else
                    if f then
                      .join 1 2
                    else
                      .colors (fun u => (vec 0 0 1 1 2 1) u)
              else
                if j then
                  if c then
                    .join 1 2
                  else
                    if f then
                      .join 1 2
                    else
                      .join 1 5
                else
                  if c then
                    .join 1 2
                  else
                    if f then
                      .join 1 2
                    else
                      .colors (fun u => (vec 0 0 1 0 2 1) u)
            else
              if i then
                if j then
                  .join 0 5
                else
                  if c then
                    .join 1 5
                  else
                    if f then
                      .big 2 1 3
                    else
                      .colors (fun u => (vec 0 0 1 2 1 2) u)
              else
                if f then
                  .big 2 1 3
                else
                  if c then
                    if j then
                      .colors (fun u => (vec 0 0 1 2 1 1) u)
                    else
                      .colors (fun u => (vec 0 1 2 0 1 2) u)
                  else
                    .colors (fun u => (vec 0 0 1 1 2 2) u)
        else
          if i then
            if j then
              .join 0 5
            else
              if b then
                if c then
                  if e then
                    .join 1 3
                  else
                    if f then
                      .join 2 3
                    else
                      .big 1 2 5
                else
                  if f then
                    .join 2 3
                  else
                    if e then
                      .big 3 0 4
                    else
                      .colors (fun u => (vec 0 1 0 2 1 2) u)
              else
                if c then
                  if e then
                    .join 1 3
                  else
                    if f then
                      .colors (fun u => (vec 0 0 1 2 1 2) u)
                    else
                      .colors (fun u => (vec 0 1 0 2 1 2) u)
                else
                  if e then
                    if f then
                      .big 2 1 5
                    else
                      .colors (fun u => (vec 0 0 1 2 1 2) u)
                  else
                    .colors (fun u => (vec 0 0 1 2 1 2) u)
          else
            if c then
              if b then
                if j then
                  if f then
                    .join 1 4
                  else
                    if e then
                      .join 2 4
                    else
                      .big 1 2 5
                else
                  .big 1 2 5
              else
                if e then
                  if j then
                    .join 2 4
                  else
                    if f then
                      .big 2 1 5
                    else
                      .colors (fun u => (vec 0 1 0 0 1 2) u)
                else
                  if f then
                    if j then
                      .big 4 0 3
                    else
                      .colors (fun u => (vec 0 0 1 2 1 2) u)
                  else
                    .colors (fun u => (vec 0 1 0 1 2 2) u)
            else
              if f then
                if b then
                  if j then
                    .join 1 4
                  else
                    if e then
                      .big 2 1 5
                    else
                      .colors (fun u => (vec 0 0 1 0 1 2) u)
                else
                  if e then
                    .big 2 1 5
                  else
                    .colors (fun u => (vec 0 0 1 1 2 2) u)
              else
                if b then
                  if e then
                    .colors (fun u => (vec 0 0 1 1 2 2) u)
                  else
                    .colors (fun u => (vec 0 1 0 1 2 2) u)
                else
                  .colors (fun u => (vec 0 0 1 1 2 2) u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem verify : ∀ a b c d e f g h i j : Bool, check (mat a b c d e f g h i j) (proofFor a b c d e f g h i j) = true := by
  decide +kernel
end Relative.SixCase
