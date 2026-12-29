/-!
# The Kilominx (2×2×2 Megaminx) in fifth turns

Faces are `0` (top), `1 .. 5` (upper ring), `6 .. 10` (lower ring) and `11` (bottom).
Every face carries five stickers.  Sticker `5 * f + i` lies on face `f`, at the corner
where `f` meets its `i`-th and `(i+1)`-th neighbour.
-/
namespace Kilominx

/-- The neighbours of each face, clockwise seen from outside. -/
def ring : Nat → List Nat
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 8, 9, 2]
  | 2 => [0, 1, 9, 10, 3]
  | 3 => [0, 2, 10, 6, 4]
  | 4 => [0, 3, 6, 7, 5]
  | 5 => [0, 4, 7, 8, 1]
  | 6 => [3, 10, 11, 7, 4]
  | 7 => [4, 6, 11, 8, 5]
  | 8 => [1, 5, 7, 11, 9]
  | 9 => [1, 8, 11, 10, 2]
  | 10 => [2, 9, 11, 6, 3]
  | 11 => [6, 10, 9, 8, 7]
  | _ => []

/-- Position of `a` in a list. -/
def pos (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => if a = b then 0 else pos a l + 1

/-- The sticker one step clockwise on the same face. -/
def rot (p : Nat) : Nat := p / 5 * 5 + (p % 5 + 1) % 5

/-- The next sticker on the same corner piece. -/
def mate (p : Nat) : Nat :=
  let a := (ring (p / 5)).getD (p % 5) 0
  let b := (ring (p / 5)).getD ((p % 5 + 1) % 5) 0
  5 * a + pos b (ring a)

/-- Turning face `f` clockwise by a fifth moves the corner pieces that touch `f`. -/
def cw (f p : Nat) : Nat :=
  if 60 ≤ p then p
  else if p / 5 = f then rot p
  else if mate p / 5 = f then mate (mate (rot (mate p)))
  else if mate (mate p) / 5 = f then mate (rot (mate (mate p)))
  else p

/-- A fifth turn of one face; `inv` is the anticlockwise direction. -/
structure Move where
  face : Nat
  inv : Bool
deriving DecidableEq

def act (m : Move) (p : Nat) : Nat :=
  if m.inv then cw m.face (cw m.face (cw m.face (cw m.face p))) else cw m.face p

/-- A colouring of the stickers. -/
abbrev Col := Nat → Nat

/-- The solved puzzle: every sticker has the colour of its face. -/
def std : Col := fun p => p / 5

def turn (c : Col) (m : Move) : Col := fun p => c (act m p)
def turns (c : Col) (w : List Move) : Col := w.foldl turn c

def Legal (w : List Move) : Prop := ∀ m ∈ w, m.face < 12

/-- Solved: every face shows one colour, in any orientation. -/
def Solved (c : Col) : Prop := ∀ p q, p < 60 → q < 60 → p / 5 = q / 5 → c p = c q

/-- Some position reached from the solved one cannot be solved in fewer than `k` fifth turns. -/
def GodsNumberAtLeast (k : Nat) : Prop :=
  ∃ scramble, Legal scramble ∧
    ∀ w, Legal w → Solved (turns (turns std scramble) w) → k ≤ w.length

end Kilominx
